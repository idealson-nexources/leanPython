/* Memory, threads, capsules, weak references, buffers, dates, files, contexts, the collector. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <pythread.h>
#include <datetime.h>
#include <structmember.h>

/* an object that the collector knows, with weak references and a buffer */
typedef struct { PyObject_HEAD PyObject *link; PyObject *weak; int exports; char data[8]; } Node;
static int alive = 0;
static int node_traverse(Node *n, visitproc visit, void *arg) { Py_VISIT(n->link); return 0; }
static int node_clear(Node *n) { Py_CLEAR(n->link); return 0; }
static void node_dealloc(Node *n) {
    PyObject_GC_UnTrack(n);
    if (n->weak) PyObject_ClearWeakRefs((PyObject *)n);
    node_clear(n); alive--; PyObject_GC_Del(n);
}
static PyObject *node_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    Node *n = PyObject_GC_New(Node, t);
    if (!n) return NULL;
    n->link = NULL; n->weak = NULL; n->exports = 0; memcpy(n->data, "abcdefg", 8); alive++;
    PyObject_GC_Track(n);
    return (PyObject *)n;
}
static int node_getbuffer(Node *n, Py_buffer *v, int flags) {
    if (PyBuffer_FillInfo(v, (PyObject *)n, n->data, 7, 0, flags) < 0) return -1;
    n->exports++; return 0;
}
static void node_release(Node *n, Py_buffer *v) { n->exports--; }
static PyBufferProcs node_buffer = {(getbufferproc)node_getbuffer, (releasebufferproc)node_release};
static PyMemberDef node_members[] = {{"link", T_OBJECT, offsetof(Node, link)}, {"exports", T_INT, offsetof(Node, exports), READONLY}, {NULL}};
static PyTypeObject NodeType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "system.Node", .tp_basicsize = sizeof(Node), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
    .tp_new = node_new, .tp_dealloc = (destructor)node_dealloc, .tp_traverse = (traverseproc)node_traverse, .tp_clear = (inquiry)node_clear,
    .tp_as_buffer = &node_buffer, .tp_members = node_members, .tp_weaklistoffset = offsetof(Node, weak),
};
static PyObject *count(PyObject *m, PyObject *a) { return PyLong_FromLong(alive); }

static PyObject *memory(PyObject *m, PyObject *a) {
    char *p = PyMem_Malloc(10), *q = PyObject_Malloc(10), *r = PyMem_RawCalloc(4, 4);
    int zero = r[0] == 0 && r[15] == 0;
    strcpy(p, "123456789"); strcpy(q, "abcdefghi");
    p = PyMem_Realloc(p, 100000); q = PyObject_Realloc(q, 100000);
    PyObject *o = Py_BuildValue("(ssi)", p, q, zero);
    PyMem_Free(p); PyObject_Free(q); PyMem_RawFree(r);
    return o;
}

/* a thread of C that calls Python */
static PyObject *work; static Py_tss_t key = Py_tss_NEEDS_INIT;
static void thread(void *arg) {
    int before = PyGILState_Check();
    PyGILState_STATE s = PyGILState_Ensure();
    PyThread_tss_set(&key, arg);
    PyGILState_STATE again = PyGILState_Ensure();
    PyObject *r = PyObject_CallFunction(work, "iii", before, PyGILState_Check(), (int)again);
    if (r == NULL) PyErr_WriteUnraisable(work);
    Py_XDECREF(r);
    PyGILState_Release(again);
    if (PyThread_tss_get(&key) != arg) puts("lost");
    PyGILState_Release(s);
    PyThread_release_lock((PyThread_type_lock)arg);
}
static PyObject *run_thread(PyObject *m, PyObject *f) {
    PyThread_type_lock lock = PyThread_allocate_lock();
    if (PyThread_tss_create(&key)) return PyErr_NoMemory();
    PyThread_tss_set(&key, &key);
    PyThread_acquire_lock(lock, 1);
    work = f;
    PyThread_start_new_thread(thread, lock);
    Py_BEGIN_ALLOW_THREADS
    PyThread_acquire_lock(lock, 1);
    Py_END_ALLOW_THREADS
    int own = PyThread_tss_get(&key) == &key;
    PyThread_tss_delete(&key);
    PyLockStatus late = PyThread_acquire_lock_timed(lock, 1000, 0);
    PyThread_release_lock(lock); PyThread_free_lock(lock);
    return Py_BuildValue("ii", own, (int)late);
}
static int later(void *arg) { PyObject *r = PyObject_CallNoArgs((PyObject *)arg); Py_DECREF((PyObject *)arg); if (!r) return -1; Py_DECREF(r); return 0; }
static PyObject *pending(PyObject *m, PyObject *f) { return PyLong_FromLong(Py_AddPendingCall(later, Py_NewRef(f))); }

static void forget(PyObject *c) { printf("capsule %s freed\n", PyCapsule_GetName(c)); fflush(stdout); }
static PyObject *capsule(PyObject *m, PyObject *a) {
    static int x = 7;
    PyObject *c = PyCapsule_New(&x, "system.x", forget);
    int ok = PyCapsule_CheckExact(c) && PyCapsule_IsValid(c, "system.x") && !PyCapsule_IsValid(c, "other");
    void *p = PyCapsule_GetPointer(c, "wrong");
    PyObject *t, *v, *b; PyErr_Fetch(&t, &v, &b);
    PyObject *r = Py_BuildValue("iiNi", ok, p == NULL, PyObject_Str(v), *(int *)PyCapsule_GetPointer(c, "system.x"));
    Py_XDECREF(t); Py_XDECREF(v); Py_XDECREF(b); Py_DECREF(c);
    return r;
}
static PyObject *weak(PyObject *m, PyObject *o) {
    PyObject *w = PyWeakref_NewRef(o, NULL);
    if (!w) return NULL;
    PyObject *t = PyWeakref_GetObject(w);
    return Py_BuildValue("Nii", w, PyWeakref_Check(w), t == o);
}
static PyObject *buffer(PyObject *m, PyObject *a) {
    PyObject *o; int flags = PyBUF_FULL_RO; Py_buffer v;
    if (!PyArg_ParseTuple(a, "O|i", &o, &flags) || PyObject_GetBuffer(o, &v, flags) < 0) return NULL;
    PyObject *shape = PyList_New(0);
    for (int i = 0; v.shape && i < v.ndim; i++) { PyObject *n = PyLong_FromSsize_t(v.shape[i]); PyList_Append(shape, n); Py_DECREF(n); }
    char *copy = PyMem_Malloc(v.len + 1);
    if (PyBuffer_ToContiguous(copy, &v, v.len, 'C') < 0) { PyBuffer_Release(&v); return NULL; }
    PyObject *r = Py_BuildValue("nniizNiy#", v.len, v.itemsize, v.readonly, v.ndim, v.format, shape, PyBuffer_IsContiguous(&v, 'C'), copy, v.len);
    PyMem_Free(copy); PyBuffer_Release(&v);
    return r;
}
/* write through a buffer, while Python changes the object too */
static PyObject *poke(PyObject *m, PyObject *a) {
    PyObject *o, *f; Py_buffer v;
    if (!PyArg_ParseTuple(a, "OO", &o, &f) || PyObject_GetBuffer(o, &v, PyBUF_WRITABLE) < 0) return NULL;
    ((char *)v.buf)[0] = 'X';
    PyObject *r = PyObject_CallNoArgs(f);
    char c = ((char *)v.buf)[1];
    ((char *)v.buf)[2] = 'Z';
    PyBuffer_Release(&v);
    return r ? Py_BuildValue("Nc", r, c) : NULL;
}
static PyObject *view(PyObject *m, PyObject *a) { static char mem[] = "memory"; return PyMemoryView_FromMemory(mem, 6, PyBUF_WRITE); }

static PyObject *dates(PyObject *m, PyObject *o) {
    if (o == Py_None)
        return Py_BuildValue("NNNN", PyDate_FromDate(2024, 2, 29), PyDateTime_FromDateAndTime(2024, 2, 29, 1, 2, 3, 4),
                             PyTime_FromTime(5, 6, 7, 8), PyDelta_FromDSU(1, 2, 3));
    if (PyDateTime_Check(o))
        return Py_BuildValue("siiiiiiiO", "datetime", PyDateTime_GET_YEAR(o), PyDateTime_GET_MONTH(o), PyDateTime_GET_DAY(o), PyDateTime_DATE_GET_HOUR(o),
                             PyDateTime_DATE_GET_MINUTE(o), PyDateTime_DATE_GET_SECOND(o), PyDateTime_DATE_GET_MICROSECOND(o), PyDateTime_DATE_GET_TZINFO(o));
    if (PyDate_Check(o)) return Py_BuildValue("siii", "date", PyDateTime_GET_YEAR(o), PyDateTime_GET_MONTH(o), PyDateTime_GET_DAY(o));
    if (PyTime_Check(o)) return Py_BuildValue("siiii", "time", PyDateTime_TIME_GET_HOUR(o), PyDateTime_TIME_GET_MINUTE(o), PyDateTime_TIME_GET_SECOND(o), PyDateTime_TIME_GET_MICROSECOND(o));
    if (PyDelta_Check(o)) return Py_BuildValue("siii", "delta", PyDateTime_DELTA_GET_DAYS(o), PyDateTime_DELTA_GET_SECONDS(o), PyDateTime_DELTA_GET_MICROSECONDS(o));
    return PyUnicode_FromString("no date");
}
static PyObject *files(PyObject *m, PyObject *a) {
    PyObject *f, *p;
    if (!PyArg_ParseTuple(a, "OO", &f, &p)) return NULL;
    int fd = PyObject_AsFileDescriptor(f);
    if (fd < 0 || PyFile_WriteString("written\n", f) < 0 || PyFile_WriteObject(p, f, Py_PRINT_RAW) < 0) return NULL;
    PyObject *path = PyOS_FSPath(p);
    return path ? Py_BuildValue("iN", fd > 2, path) : NULL;
}
static PyObject *numbers(PyObject *m, PyObject *a) {
    char *end; const char *s; int t; PyObject *r = PyList_New(0), *o;
    static struct { double x; char c; int p, f; } cases[] = {{1.0, 'r', 0, Py_DTSF_ADD_DOT_0}, {1.0, 'r', 0, 0}, {1e100, 'r', 0, 0}, {3.14159, 'f', 2, Py_DTSF_SIGN},
        {-0.5, 'e', 3, 0}, {1234567.0, 'g', 3, 0}, {1234567.0, 'G', 3, Py_DTSF_ALT}, {Py_HUGE_VAL, 'r', 0, 0}, {-Py_HUGE_VAL, 'F', 1, 0}, {0.1, 'r', 0, 0}};
    for (int i = 0; i < 10; i++) {
        char *b = PyOS_double_to_string(cases[i].x, cases[i].c, cases[i].p, cases[i].f, &t);
        o = Py_BuildValue("si", b, t); PyMem_Free(b); PyList_Append(r, o); Py_DECREF(o);
    }
    s = "2.5e3xyz"; double x = PyOS_string_to_double(s, &end, NULL);
    o = Py_BuildValue("ds", x, end); PyList_Append(r, o); Py_DECREF(o);
    PyOS_string_to_double(s, NULL, NULL);
    PyObject *e = PyErr_GetRaisedException(); PyList_Append(r, e); Py_DECREF(e);
    char small[5]; int n = PyOS_snprintf(small, 5, "%d-%s", 12, "long");
    o = Py_BuildValue("sii", small, n, PyOS_stricmp("ABC", "abd") < 0); PyList_Append(r, o); Py_DECREF(o);
    return r;
}
static PyObject *context(PyObject *m, PyObject *a) {
    PyObject *v = PyContextVar_New("var", NULL), *x = NULL, *y = NULL, *z = NULL, *one = PyLong_FromLong(1000);
    int r = PyContextVar_Get(v, NULL, &x);
    PyObject *t = PyContextVar_Set(v, one);
    PyContextVar_Get(v, NULL, &y);
    PyObject *c = PyContext_CopyCurrent();
    PyContextVar_Reset(v, t);
    PyContextVar_Get(v, Py_None, &z);
    PyContext_Enter(c);
    PyObject *w; PyContextVar_Get(v, NULL, &w);
    PyContext_Exit(c);
    return Py_BuildValue("iiNNNi", r, x == NULL, y, z, w, PyContext_CheckExact(c));
}
static PyObject *run(PyObject *m, PyObject *d) {
    PyObject *r = PyRun_String("a + 1", Py_eval_input, d, d);
    if (!r) return NULL;
    PyObject *s = PyRun_String("b = a * 2\nc = [b]", Py_file_input, d, d);
    int bad = PyRun_SimpleString("import sys; print('simple', file=sys.stdout); 1/0");
    PyObject *code = Py_CompileString("x y", "name", Py_file_input);
    PyObject *e = PyErr_GetRaisedException();
    PySys_WriteStdout("%s %d %.2f\n", "written", 5, 1.5);
    PySys_FormatStdout("%R\n", d);
    return Py_BuildValue("NNiiN", r, s, bad, code == NULL, e);
}
static PyObject *sysobj(PyObject *m, PyObject *a) {
    PyObject *path = PySys_GetObject("maxunicode"), *none = PySys_GetObject("nothing here");
    PySys_SetObject("from_c", Py_True);
    PyObject *was = PySys_GetObject("from_c"); int set = was == Py_True;
    PySys_SetObject("from_c", NULL);
    return Py_BuildValue("Oiiii", path, none == NULL, set, PySys_GetObject("from_c") == NULL, PySys_Audit("system.event", "is", 1, "two"));
}
static PyMethodDef methods[] = {
    {"count", count, METH_NOARGS}, {"memory", memory, METH_NOARGS}, {"run_thread", run_thread, METH_O}, {"pending", pending, METH_O}, {"capsule", capsule, METH_NOARGS},
    {"weak", weak, METH_O}, {"buffer", buffer, METH_VARARGS}, {"poke", poke, METH_VARARGS}, {"view", view, METH_NOARGS}, {"dates", dates, METH_O},
    {"files", files, METH_VARARGS}, {"numbers", numbers, METH_NOARGS}, {"context", context, METH_NOARGS}, {"run", run, METH_O}, {"sysobj", sysobj, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "system", NULL, -1, methods};
PyMODINIT_FUNC PyInit_system(void) {
    PyDateTime_IMPORT;
    if (!PyDateTimeAPI || PyType_Ready(&NodeType) < 0) return NULL;
    PyObject *m = PyModule_Create(&def);
    if (m) PyModule_AddObjectRef(m, "Node", (PyObject *)&NodeType);
    return m;
}
