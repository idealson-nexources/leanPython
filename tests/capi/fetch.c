// PyObject_GetAttr, PyObject_VectorcallMethod and PyObject_Str asked by C of objects of C: getters, methods and `tp_str` of the class, of a base, of a subclass in Python; what they return wrongly
#include <Python.h>
typedef struct { PyObject_HEAD PyObject *v; } Box;
static PyObject *box_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    PyObject *v = Py_None;
    if (!PyArg_ParseTuple(a, "|O", &v)) return NULL;
    Box *b = (Box *)t->tp_alloc(t, 0);
    if (b) b->v = Py_NewRef(v);
    return (PyObject *)b;
}
static void box_dealloc(Box *b) { Py_XDECREF(b->v); Py_TYPE(b)->tp_free(b); }
static PyObject *box_get(Box *b, void *c) { return c ? Py_BuildValue("(sO)", (char *)c, b->v) : Py_NewRef(b->v); }
static PyObject *box_bad(Box *b, void *c) { PyErr_Format(PyExc_AttributeError, "no %R", b->v); return NULL; }
static PyObject *box_worse(Box *b, void *c) { PyErr_SetString(PyExc_KeyError, "worse"); return NULL; }
static int box_set(Box *b, PyObject *v, void *c) { return 0; }
static PyGetSetDef box_getset[] = {{"v", (getter)box_get, (setter)box_set}, {"named", (getter)box_get, NULL, NULL, "closure"}, {"bad", (getter)box_bad}, {"worse", (getter)box_worse},
    {"unread", NULL, (setter)box_set}, {0}};
static PyObject *box_m(Box *b, PyObject *x) { return Py_BuildValue("(sOO)", "m", b->v, x); }
static PyMethodDef box_methods[] = {{"m", (PyCFunction)box_m, METH_O}, {0}};
static PyObject *box_str(Box *b) {
    if (b->v == Py_None) { PyErr_SetString(PyExc_ValueError, "no text"); return NULL; }
    return Py_NewRef(b->v);
}
static PyObject *nest_str(Box *b) { return PyObject_Str(b->v); }
#define TYPE(N, ...) static PyTypeObject N##_Type = { PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "fetch." #N, .tp_basicsize = sizeof(Box), \
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, .tp_dealloc = (destructor)box_dealloc, __VA_ARGS__ }
TYPE(Base, .tp_new = box_new, .tp_getset = box_getset, .tp_methods = box_methods, .tp_str = (reprfunc)box_str);
TYPE(Child, .tp_base = &Base_Type);
TYPE(Nest, .tp_new = box_new, .tp_str = (reprfunc)nest_str);
static PyObject *get(PyObject *m, PyObject *a) { PyObject *o, *n; return PyArg_ParseTuple(a, "OO", &o, &n) ? PyObject_GetAttr(o, n) : NULL; }
static PyObject *str(PyObject *m, PyObject *o) { return PyObject_Str(o); }
static PyObject *meth(PyObject *m, PyObject *a) {
    PyObject *o, *n, *x;
    if (!PyArg_ParseTuple(a, "OOO", &o, &n, &x)) return NULL;
    PyObject *args[] = {NULL, o, x};
    return PyObject_VectorcallMethod(n, args + 1, 2 | PY_VECTORCALL_ARGUMENTS_OFFSET, NULL);
}
static PyMethodDef methods[] = {{"get", get, METH_VARARGS}, {"str", str, METH_O}, {"meth", meth, METH_VARARGS}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "fetch", NULL, -1, methods };
PyMODINIT_FUNC PyInit_fetch(void) {
    PyObject *m = PyModule_Create(&def);
    if (!m || PyModule_AddType(m, &Base_Type) || PyModule_AddType(m, &Child_Type) || PyModule_AddType(m, &Nest_Type)) return NULL;
    return m;
}
