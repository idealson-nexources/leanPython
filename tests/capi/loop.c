/* A call of C that does not end, like the loop of a server: what it releases must go when nothing else has it, and must stay as long as something has. */
#include <Python.h>

/* loop(f): call f until it gives None, and release what it gives */
static PyObject *loop(PyObject *self, PyObject *f) {
    for (;;) {
        PyObject *r = PyObject_CallNoArgs(f);
        if (!r) return NULL;
        int end = r == Py_None;
        Py_DECREF(r);
        if (end) Py_RETURN_NONE;
    }
}
/* look(): the frame of the caller, released at once, as greenlet does at each switch */
static PyObject *look(PyObject *self, PyObject *none) {
    PyFrameObject *f = PyThreadState_GetFrame(PyThreadState_Get());
    Py_XDECREF(f);
    Py_RETURN_NONE;
}
/* inside(bytes, text, tuple, list, f): what is in objects that the caller has, read before f() and after it, without a reference to them */
static PyObject *inside(PyObject *self, PyObject *args) {
    PyObject *g, *f, *o[4];
    if (!PyArg_ParseTuple(args, "OO", &g, &f)) return NULL;
    /* new references, given back */
    for (int i = 0; i < 4; i++) {
        PyObject *n = PyLong_FromLong(i);
        o[i] = PyObject_CallOneArg(g, n);
        Py_DECREF(n);
        if (!o[i]) return NULL;
    }
    const char *b = PyBytes_AsString(o[0]), *s = PyUnicode_AsUTF8(o[1]);
    PyObject *t = PyTuple_GetItem(o[2], 0), *l = PyList_GetItem(o[3], 0);
    if (!b || !s || !t || !l) return NULL;
    PyObject *was = Py_BuildValue("(ssOO)", b, s, t, l);
    for (int i = 0; i < 4; i++) Py_DECREF(o[i]);
    PyObject *r = PyObject_CallNoArgs(f);
    if (!r) return NULL;
    Py_DECREF(r);
    return Py_BuildValue("(NssOOi)", was, b, s, t, l, Py_REFCNT(o[2]) > 0);
}
static PyMethodDef methods[] = {{"loop", loop, METH_O}, {"look", look, METH_NOARGS}, {"inside", inside, METH_VARARGS}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "loop", 0, 0, methods};
PyMODINIT_FUNC PyInit_loop(void) { return PyModule_Create(&def); }
