// Types in memory that C code took itself, as those of numpy, and static ones: what stands before them is anything
#include <Python.h>
#include <stdlib.h>
#include <string.h>
typedef struct { PyTypeObject type; long mark; } Marked;
static struct { char text[64]; Marked t; } fixed;
static PyTypeObject *all[8];
static int count;
static int start(Marked *t, const char *name, long mark, PyTypeObject *meta) {
    Py_SET_REFCNT((PyObject *)t, 1);
    t->type.tp_name = name; t->type.tp_basicsize = sizeof(PyObject); t->type.tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE;
    t->type.tp_new = PyType_GenericNew; t->mark = mark;
    if (meta) Py_SET_TYPE((PyObject *)t, meta);
    if (PyType_Ready(&t->type) < 0) return -1;
    all[count++] = &t->type;
    return 0;
}
// the type and the number behind it, for each: the same block each time
static PyObject *look(PyObject *m, PyObject *o) {
    for (int i = 0; i < count; i++) if ((PyObject *)all[i] == o) return Py_BuildValue("iNl", i, PyUnicode_FromString(all[i]->tp_name), ((Marked *)o)->mark);
    Py_RETURN_NONE;
}
static PyObject *get(PyObject *m, PyObject *i) { return Py_NewRef((PyObject *)all[PyLong_AsLong(i)]); }
static PyMethodDef methods[] = {{"look", look, METH_O}, {"get", get, METH_O}, {0}};
static struct PyModuleDef def = { PyModuleDef_HEAD_INIT, "before", NULL, -1, methods };
static Marked meta;
PyMODINIT_FUNC PyInit_before(void) {
    static const int fill[] = {0, 0xff, 'a', 0x20, 0x01};
    memset(fixed.text, 'x', sizeof fixed.text);
    if (start(&fixed.t, "before.Fixed", 7, NULL)) return NULL;
    meta.type.tp_base = &PyType_Type;
    Py_SET_REFCNT((PyObject *)&meta, 1);
    meta.type.tp_name = "before.Meta"; meta.type.tp_flags = Py_TPFLAGS_DEFAULT; meta.type.tp_basicsize = sizeof(PyHeapTypeObject);
    if (PyType_Ready(&meta.type) < 0) return NULL;
    static const char *names[] = {"before.A", "before.B", "before.C", "before.D", "before.E"};
    for (int i = 0; i < 5; i++) {
        size_t room = sizeof(PyHeapTypeObject) + 64;
        char *p = calloc(1, 64 + room);
        memset(p, fill[i], 64);
        if (start((Marked *)(p + 64), names[i], 100 + i, i % 2 ? &meta.type : NULL)) return NULL;
    }
    return PyModule_Create(&def);
}
