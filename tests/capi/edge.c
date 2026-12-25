// What stands at the very end of the memory that can be read: nothing may be read after it.
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <frameobject.h>
#include <stdarg.h>
#include <sys/mman.h>
#include <unistd.h>

// `size` bytes at the end of a page that no page follows
static char *at_end(const void *data, size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    char *p = mmap(NULL, 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED || mprotect(p + page, page, PROT_NONE)) return NULL;
    return memcpy(p + page - size, data, size);
}
static PyObject *texts(PyObject *m, PyObject *a) {
    const char *t = at_end("abc", 3), *u = at_end("caf\xc3\xa9", 5);
    const wchar_t *w = (const wchar_t *)at_end(L"xyz", 3 * sizeof(wchar_t));
    PyErr_Format(PyExc_ValueError, "<%.3s>", t);
    PyObject *e = PyErr_GetRaisedException();
    PyObject *r = Py_BuildValue("(NNNNNNNN)", PyUnicode_FromFormat("<%.3s>", t), PyUnicode_FromFormat("<%5.2s|%-5.3s>", t, t), PyUnicode_FromFormat("<%.5s|%.4s>", u, u),
        PyUnicode_FromFormat("<%.0s>", t + 3), PyUnicode_FromFormat("<%.3ls|%.0ls>", w, w + 3), PyBytes_FromFormat("<%.3s>", t), PyUnicode_FromFormat("<%.3V>", NULL, t), e);
    return r;
}
// an object that has nothing but its header, and neither a capsule nor a sequence
static PyTypeObject small_type = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "edge.Small", .tp_basicsize = sizeof(PyObject), .tp_flags = Py_TPFLAGS_DEFAULT};
static PyObject *capsules(PyObject *m, PyObject *name) {
    void *p = PyCapsule_Import(PyUnicode_AsUTF8(name), 0);
    if (!p) return NULL;
    return PyUnicode_FromString(p);
}
static PyObject *item(PyObject *m, PyObject *o) { return PySequence_GetItem(o, 0); }
static PyObject *is_capsule(PyObject *m, PyObject *o) { return Py_BuildValue("(iis)", PyCapsule_IsValid(o, NULL), PyCapsule_CheckExact(o), PyCapsule_GetPointer(o, NULL) ? "pointer" : (PyErr_Clear(), "none")); }
static PyObject *new_of(PyObject *m, PyObject *t) {
    PyObject *no = PyTuple_New(0), *r = ((PyTypeObject *)t)->tp_new((PyTypeObject *)t, no, NULL);
    Py_DECREF(no);
    return r;
}
static PyObject *frame(PyObject *m, PyObject *args) {
    PyObject *code, *globals;
    if (!PyArg_ParseTuple(args, "O!O!", &PyCode_Type, &code, &PyDict_Type, &globals)) return NULL;
    return (PyObject *)PyFrame_New(PyThreadState_Get(), (PyCodeObject *)code, globals, NULL);
}
static PyMethodDef defs[] = {{"texts", texts, METH_NOARGS}, {"capsules", capsules, METH_O}, {"item", item, METH_O}, {"is_capsule", is_capsule, METH_O}, {"new_of", new_of, METH_O}, {"frame", frame, METH_VARARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "edge", NULL, -1, defs};
PyMODINIT_FUNC PyInit_edge(void) {
    PyObject *m = PyModule_Create(&def);
    if (!m || PyType_Ready(&small_type) < 0) return NULL;
    PyObject head = {.ob_refcnt = 1000, .ob_type = &small_type}, *o = (PyObject *)at_end(&head, sizeof head);
    PyModule_AddObjectRef(m, "small", o);
    PyModule_AddObject(m, "good", PyCapsule_New("the pointer", "edge.good", NULL));
    PyModule_AddObject(m, "misnamed", PyCapsule_New("the pointer", "other", NULL));
    PyModule_AddObject(m, "unnamed", PyCapsule_New("the pointer", NULL, NULL));
    return m;
}
