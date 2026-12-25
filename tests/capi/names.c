/* `__module__` of classes made in C: a static type is known by its full name alone, a heap type by what its dict holds. */
#include <Python.h>
static PyObject *module_of(PyObject *s, void *c) { return PyUnicode_FromString("of the object"); }
static PyGetSetDef get[] = {{"__module__", module_of}, {NULL}};
#define STATIC(id, name, ...) static PyTypeObject id = {PyVarObject_HEAD_INIT(NULL, 0) .tp_name = name, .tp_basicsize = sizeof(PyObject), \
    .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE, .tp_new = PyType_GenericNew, __VA_ARGS__};
STATIC(Plain, "names.sub.Plain")
STATIC(Get, "names.sub.Get", .tp_getset = get)
STATIC(Dict, "names.sub.Dict")
STATIC(Short, "Short", .tp_getset = get)
static PyType_Slot none[] = {{0}}, getset[] = {{Py_tp_getset, get}, {0}};
#define SPEC(id, name, more, slots) static PyType_Spec id = {name, sizeof(PyObject), 0, Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE | more, slots};
SPEC(heap, "names.sub.Heap", 0, none)
SPEC(heapGet, "names.sub.HeapGet", 0, getset)
SPEC(heapFixed, "names.sub.HeapFixed", Py_TPFLAGS_IMMUTABLETYPE, getset)
SPEC(heapShort, "HeapShort", 0, none)
SPEC(heapShortGet, "HeapShortGet", 0, getset)
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "names", NULL, -1};
PyMODINIT_FUNC PyInit_names(void) {
    PyObject *m = PyModule_Create(&def), *text = PyUnicode_FromString("not the name");
    PyTypeObject *l[] = {&Plain, &Get, &Dict, &Short};
    Dict.tp_dict = PyDict_New();
    PyDict_SetItemString(Dict.tp_dict, "__module__", text);
    // `PyModule_AddType` takes a type with a dict for one that is ready
    if (PyType_Ready(&Dict) < 0) return NULL;
    for (int i = 0; i < 4; i++) if (PyModule_AddType(m, l[i]) < 0) return NULL;
    PyType_Spec *s[] = {&heap, &heapGet, &heapFixed, &heapShort, &heapShortGet};
    for (int i = 0; i < 5; i++) {
        PyObject *t = PyType_FromSpec(s[i]);
        if (!t || PyModule_AddType(m, (PyTypeObject *)t) < 0) return NULL;
    }
    return m;
}
