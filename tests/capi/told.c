/* The end of functions, code objects and dicts is told with the address that C code knows, whatever had or has the same place in memory. */
#include <Python.h>
#define MOST 256
static void *known[MOST];
static int count, told, other;
static int ended(void *p)
{
    for (int i = 0; i < count; i++)
        if (known[i] == p) { known[i] = NULL; told++; return 0; }
    other++;
    return 0;
}
static int on_dict(PyDict_WatchEvent e, PyObject *d, PyObject *k, PyObject *v) { return e == PyDict_EVENT_DEALLOCATED ? ended(d) : 0; }
static int on_func(PyFunction_WatchEvent e, PyFunctionObject *f, PyObject *v) { return e == PyFunction_EVENT_DESTROY ? ended(f) : 0; }
static int on_code(PyCodeEvent e, PyCodeObject *c) { return e == PY_CODE_EVENT_DESTROY ? ended(c) : 0; }
static int dicts, funcs, codes;
static PyObject *start(PyObject *self, PyObject *none)
{
    dicts = PyDict_AddWatcher(on_dict); funcs = PyFunction_AddWatcher(on_func); codes = PyCode_AddWatcher(on_code);
    if (dicts < 0 || funcs < 0 || codes < 0) return NULL;
    Py_RETURN_NONE;
}
static PyObject *stop(PyObject *self, PyObject *none)
{
    if (PyDict_ClearWatcher(dicts) || PyFunction_ClearWatcher(funcs) || PyCode_ClearWatcher(codes)) return NULL;
    Py_RETURN_NONE;
}
/* C code gets an object, and keeps nothing. */
static PyObject *touch(PyObject *self, PyObject *o) { Py_RETURN_NONE; }
static PyObject *know(PyObject *self, PyObject *o)
{
    if (count == MOST) { PyErr_SetString(PyExc_ValueError, "too many"); return NULL; }
    if (PyDict_Check(o) && PyDict_Watch(dicts, o)) return NULL;
    known[count++] = o;
    Py_RETURN_NONE;
}
/* How many of the known ones were not told of since the last call; others, which the program did not make known, may end too. */
static PyObject *missing(PyObject *self, PyObject *none)
{
    int n = count - told;
    count = told = other = 0;
    return PyLong_FromLong(n);
}
static PyMethodDef methods[] = {{"start", start, METH_NOARGS}, {"stop", stop, METH_NOARGS}, {"touch", touch, METH_O}, {"know", know, METH_O},
                                {"missing", missing, METH_NOARGS}, {0}};
static struct PyModuleDef module = {PyModuleDef_HEAD_INIT, "told", 0, -1, methods};
PyMODINIT_FUNC PyInit_told(void) { return PyModule_Create(&module); }
