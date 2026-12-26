#include <Python.h>
#include <stddef.h>
#define T(f) {#f, offsetof(PyTypeObject, f)}
static struct { const char *n; size_t o; } ty[] = {T(tp_name),T(tp_dealloc),T(tp_vectorcall_offset),T(tp_getattr),T(tp_setattr),T(tp_as_async),T(tp_repr),T(tp_as_number),T(tp_as_sequence),T(tp_as_mapping),
 T(tp_hash),T(tp_call),T(tp_str),T(tp_getattro),T(tp_setattro),T(tp_as_buffer),T(tp_doc),T(tp_traverse),T(tp_clear),T(tp_richcompare),T(tp_weaklistoffset),T(tp_iter),T(tp_iternext),T(tp_methods),T(tp_members),
 T(tp_getset),T(tp_base),T(tp_dict),T(tp_descr_get),T(tp_descr_set),T(tp_dictoffset),T(tp_init),T(tp_alloc),T(tp_new),T(tp_free),T(tp_is_gc),T(tp_bases),T(tp_mro),T(tp_cache),T(tp_subclasses),T(tp_weaklist),T(tp_del),T(tp_finalize),T(tp_vectorcall)};
#define N(f) {#f, offsetof(PyNumberMethods, f)}
#define S(f) {#f, offsetof(PySequenceMethods, f)}
#define M(f) {#f, offsetof(PyMappingMethods, f)}
#define A(f) {#f, offsetof(PyAsyncMethods, f)}
#define B(f) {#f, offsetof(PyBufferProcs, f)}
static struct { const char *n; size_t o; } nu[] = {N(nb_add),N(nb_subtract),N(nb_multiply),N(nb_remainder),N(nb_divmod),N(nb_power),N(nb_negative),N(nb_positive),N(nb_absolute),N(nb_bool),N(nb_invert),N(nb_lshift),N(nb_rshift),N(nb_and),N(nb_xor),N(nb_or),N(nb_int),N(nb_float),
 N(nb_inplace_add),N(nb_inplace_subtract),N(nb_inplace_multiply),N(nb_inplace_remainder),N(nb_inplace_power),N(nb_inplace_lshift),N(nb_inplace_rshift),N(nb_inplace_and),N(nb_inplace_xor),N(nb_inplace_or),N(nb_floor_divide),N(nb_true_divide),N(nb_inplace_floor_divide),N(nb_inplace_true_divide),N(nb_index),N(nb_matrix_multiply),N(nb_inplace_matrix_multiply),{0}},
 sq[] = {S(sq_length),S(sq_concat),S(sq_repeat),S(sq_item),S(sq_ass_item),S(sq_contains),S(sq_inplace_concat),S(sq_inplace_repeat),{0}}, mp[] = {M(mp_length),M(mp_subscript),M(mp_ass_subscript),{0}},
 as[] = {A(am_await),A(am_aiter),A(am_anext),A(am_send),{0}}, bf[] = {B(bf_getbuffer),B(bf_releasebuffer),{0}};
static void sub(PyObject *d, void *p, void *q) { struct { const char *n; size_t o; } *f = q; if (p) for (; f->n; f++) { PyObject *v = PyLong_FromLong(*(void**)((char*)p + f->o) != 0); PyDict_SetItemString(d, f->n, v); } }
static PyObject *fields(PyObject *m, PyObject *o)
{
    PyTypeObject *t = (PyTypeObject*)o; PyObject *d = PyDict_New();
    for (size_t i = 0; i < sizeof ty / sizeof *ty; i++) PyDict_SetItemString(d, ty[i].n, PyLong_FromLong(*(void**)((char*)o + ty[i].o) != 0));
    PyDict_SetItemString(d, "name", PyUnicode_FromString(t->tp_name)); PyDict_SetItemString(d, "flags", PyLong_FromUnsignedLong(t->tp_flags & ~0x80000ul));
    PyDict_SetItemString(d, "sizes", Py_BuildValue("nn", t->tp_basicsize, t->tp_itemsize));
    sub(d, t->tp_as_number, nu); sub(d, t->tp_as_sequence, sq); sub(d, t->tp_as_mapping, mp); sub(d, t->tp_as_async, as); sub(d, t->tp_as_buffer, bf);
    if (t->tp_flags & Py_TPFLAGS_HEAPTYPE) { PyHeapTypeObject *h = (PyHeapTypeObject*)o;
        PyDict_SetItemString(d, "ht_name", h->ht_name ? h->ht_name : Py_None); PyDict_SetItemString(d, "ht_qualname", h->ht_qualname ? h->ht_qualname : Py_None);
        PyDict_SetItemString(d, "ht_slots", h->ht_slots ? PyObject_Repr(h->ht_slots) : Py_None); PyDict_SetItemString(d, "ht_module", h->ht_module ? PyObject_Repr((PyObject*)Py_TYPE(h->ht_module)) : Py_None);
        PyDict_SetItemString(d, "ht_module_name", h->ht_module && PyModule_Check(h->ht_module) ? PyModule_GetNameObject(h->ht_module) : Py_None);
        PyDict_SetItemString(d, "ht_cached_keys", PyLong_FromLong(h->ht_cached_keys != 0));
        PyDict_SetItemString(d, "_ht_tpname", PyLong_FromLong(h->_ht_tpname != 0));
        PyDict_SetItemString(d, "_spec_cache", PyLong_FromLong(h->_spec_cache.getitem != 0));
        PyDict_SetItemString(d, "suites", Py_BuildValue("iiiii", t->tp_as_async == &h->as_async, t->tp_as_number == &h->as_number, t->tp_as_mapping == &h->as_mapping, t->tp_as_sequence == &h->as_sequence, t->tp_as_buffer == &h->as_buffer)); }
    return d;
}
static PyMethodDef meth[] = {{"fields", fields, METH_O}, {0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "typefields", 0, -1, meth};
PyMODINIT_FUNC PyInit_typefields(void) { return PyModule_Create(&def); }
