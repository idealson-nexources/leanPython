/* An allocator that refuses, and types that are watched. */
#include <Python.h>

static PyMemAllocatorEx before;
static long given, asked;

static int no(void) { return ++asked > given; }
static void *mal(void *c, size_t n) { return no() ? NULL : before.malloc(before.ctx, n); }
static void *cal(void *c, size_t n, size_t s) { return no() ? NULL : before.calloc(before.ctx, n, s); }
static void *rea(void *c, void *p, size_t n) { return no() ? NULL : before.realloc(before.ctx, p, n); }
static void fre(void *c, void *p) { before.free(before.ctx, p); }

/* After n blocks there are no more. */
static PyObject *put(PyObject *self, PyObject *arg)
{
    PyMemAllocatorEx a = {NULL, mal, cal, rea, fre};
    given = PyLong_AsLong(arg);
    asked = 0;
    PyMem_GetAllocator(PYMEM_DOMAIN_OBJ, &before);
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &a);
    Py_RETURN_NONE;
}
static PyObject *off(PyObject *self, PyObject *arg)
{
    PyMem_SetAllocator(PYMEM_DOMAIN_OBJ, &before);
    Py_RETURN_NONE;
}

static PyObject *seen;
static int changed(PyTypeObject *t) { return PyList_Append(seen, (PyObject *)t); }
static PyObject *watch(PyObject *self, PyObject *t)
{
    static int id = -1;
    if (id < 0 && (id = PyType_AddWatcher(changed)) < 0) return NULL;
    if (PyType_Watch(id, t) < 0) return NULL;
    Py_RETURN_NONE;
}

/* Types that a program may not call: C code makes their instances with the tp_new of the base. */
static PyType_Slot none[] = {{0}};
static PyType_Spec plain = {"refuse.Plain", 0, 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_DISALLOW_INSTANTIATION, none};
static PyType_Spec tuple = {"refuse.Tuple", 0, 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_DISALLOW_INSTANTIATION, none};
static PyObject *make(PyObject *self, PyObject *args)
{
    PyTypeObject *base, *t;
    PyObject *a;
    if (!PyArg_ParseTuple(args, "O!O!O!", &PyType_Type, &base, &PyType_Type, &t, &PyTuple_Type, &a)) return NULL;
    return base->tp_new(t, a, NULL);
}

static PyMethodDef defs[] = {
    {"make", make, METH_VARARGS},
    {"put", put, METH_O}, {"off", off, METH_NOARGS}, {"watch", watch, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "refuse", NULL, -1, defs};
PyMODINIT_FUNC PyInit_refuse(void)
{
    PyObject *m = PyModule_Create(&def);
    if (m && (!(seen = PyList_New(0)) || PyModule_AddObjectRef(m, "seen", seen) < 0)) return NULL;
    if (m && PyModule_AddObject(m, "Plain", PyType_FromSpec(&plain)) < 0) return NULL;
    if (m && PyModule_AddObject(m, "Tuple", PyType_FromSpecWithBases(&tuple, (PyObject *)&PyTuple_Type)) < 0) return NULL;
    return m;
}
