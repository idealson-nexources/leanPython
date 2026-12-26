/* The tables of the frozen modules, as `ctypes` and programs that embed read them. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
PyAPI_DATA(const struct _frozen *) _PyImport_FrozenBootstrap;
PyAPI_DATA(const struct _frozen *) _PyImport_FrozenStdlib;
PyAPI_DATA(const struct _frozen *) _PyImport_FrozenTest;

static PyObject *tables(PyObject *m, PyObject *none)
{
    const struct _frozen *all[] = {_PyImport_FrozenBootstrap, _PyImport_FrozenStdlib, _PyImport_FrozenTest};
    PyObject *r = PyList_New(0);
    for (int i = 0; i < 3; i++)
        for (const struct _frozen *p = all[i]; p->name; p++) {
            PyObject *code = p->get_code ? p->get_code() : PyErr_Format(PyExc_ValueError, "no get_code for %s", p->name);
            if (!code) return NULL;
            PyObject *t = Py_BuildValue("(isiN)", i, p->name, p->is_package, code);
            PyList_Append(r, t); Py_DECREF(t);
        }
    return r;
}
static PyObject *load(PyObject *m, PyObject *name)
{
    int n = PyImport_ImportFrozenModuleObject(name);
    return n < 0 ? NULL : PyLong_FromLong(n);
}
static PyMethodDef methods[] = {{"tables", tables, METH_NOARGS}, {"load", load, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "frozen", NULL, -1, methods};
PyMODINIT_FUNC PyInit_frozen(void) { return PyModule_Create(&def); }
