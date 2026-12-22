#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>
/* a static type with everything */
typedef struct { PyObject_HEAD int x; double d; PyObject *o; char *s; PyObject *dict; PyObject *weak; } Pt;
static PyTypeObject Pt_Type;
static int Pt_init(Pt *p, PyObject *a, PyObject *k) {
  static char *kl[] = {"x","d","o",0}; PyObject *o = 0;
  if (!PyArg_ParseTupleAndKeywords(a,k,"|idO:Pt",kl,&p->x,&p->d,&o)) return -1;
  if (o) { Py_INCREF(o); Py_XSETREF(p->o,o); }
  return 0; }
static PyObject *Pt_new(PyTypeObject *t, PyObject *a, PyObject *k) {
  Pt *p = (Pt*)t->tp_alloc(t,0); if (p) { p->x = 7; p->s = "text"; } return (PyObject*)p; }
static int freed;
static int Pt_trav(Pt *p, visitproc visit, void *arg) { Py_VISIT(p->o); Py_VISIT(p->dict); return 0; }
static int Pt_clear(Pt *p) { Py_CLEAR(p->o); Py_CLEAR(p->dict); return 0; }
static void Pt_dealloc(Pt *p) { PyObject_GC_UnTrack(p); if (p->weak) PyObject_ClearWeakRefs((PyObject*)p); Pt_clear(p); freed++; Py_TYPE(p)->tp_free(p); }
static PyObject *Pt_repr(Pt *p) { return PyUnicode_FromFormat("Pt(%d)", p->x); }
static PyObject *Pt_add(PyObject *a, PyObject *b) {
  if (!PyObject_TypeCheck(a,&Pt_Type) || !PyObject_TypeCheck(b,&Pt_Type)) Py_RETURN_NOTIMPLEMENTED;
  return PyLong_FromLong(((Pt*)a)->x + ((Pt*)b)->x); }
static int Pt_bool(Pt *p) { return p->x != 0; }
static Py_ssize_t Pt_len(Pt *p) { if (p->x < 0) { PyErr_SetString(PyExc_ValueError,"negative"); return -1; } return p->x; }
static PyObject *Pt_item(Pt *p, Py_ssize_t i) { if (i < 0 || i >= p->x) { PyErr_SetString(PyExc_IndexError,"out of Pt"); return 0; } return PyLong_FromSsize_t(i*i); }
static Py_hash_t Pt_hash(Pt *p) { return p->x + 1000; }
static PyObject *Pt_cmp(Pt *a, PyObject *b, int op) {
  if (!PyObject_TypeCheck(b,&Pt_Type)) Py_RETURN_NOTIMPLEMENTED;
  Py_RETURN_RICHCOMPARE(a->x, ((Pt*)b)->x, op); }
static PyObject *Pt_call(Pt *p, PyObject *a, PyObject *k) { return Py_BuildValue("iOO", p->x, a, k ? k : Py_None); }
static PyObject *m_no(Pt *p, PyObject *u) { return PyLong_FromLong(p->x); }
static PyObject *m_o(Pt *p, PyObject *o) { return Py_BuildValue("(iO)", p->x, o); }
static PyObject *m_var(Pt *p, PyObject *a) { return Py_NewRef(a); }
static PyObject *m_kw(Pt *p, PyObject *a, PyObject *k) { return Py_BuildValue("OO", a, k ? k : Py_None); }
static PyObject *m_fast(Pt *p, PyObject *const *a, Py_ssize_t n) { return n ? Py_NewRef(a[n-1]) : PyLong_FromLong(-1); }
static PyObject *m_fastkw(Pt *p, PyObject *const *a, Py_ssize_t n, PyObject *kn) { return Py_BuildValue("nO", n, kn ? kn : Py_None); }
static PyObject *m_cls(PyObject *c, PyObject *a) { return Py_BuildValue("OO", c, a); }
static PyObject *m_st(PyObject *c, PyObject *a) { return Py_BuildValue("iO", c == 0, a); }
static PyObject *m_err(Pt *p, PyObject *u) { PyErr_Format(PyExc_KeyError, "bad %d", p->x); return 0; }
static PyMethodDef Pt_meths[] = {
 {"no",(PyCFunction)m_no,METH_NOARGS,"no($self, /)\n--\n\nReturn x."}, {"o",(PyCFunction)m_o,METH_O,0}, {"var",(PyCFunction)m_var,METH_VARARGS,"plain doc"},
 {"kw",(PyCFunction)m_kw,METH_VARARGS|METH_KEYWORDS,0}, {"fast",(PyCFunction)m_fast,METH_FASTCALL,0}, {"fastkw",(PyCFunction)m_fastkw,METH_FASTCALL|METH_KEYWORDS,0},
 {"cls",m_cls,METH_VARARGS|METH_CLASS,0}, {"st",m_st,METH_VARARGS|METH_STATIC,0}, {"err",(PyCFunction)m_err,METH_NOARGS,0}, {0}};
static PyMemberDef Pt_mem[] = { {"x",T_INT,offsetof(Pt,x),0,"the x"}, {"d",T_DOUBLE,offsetof(Pt,d),READONLY,0}, {"ob",T_OBJECT,offsetof(Pt,o),0,0}, {"ox",T_OBJECT_EX,offsetof(Pt,o),0,0}, {"s",T_STRING,offsetof(Pt,s),READONLY,0}, {0}};
static PyObject *g_dbl(Pt *p, void *c) { return PyLong_FromLong(p->x * (long)(size_t)c); }
static int s_dbl(Pt *p, PyObject *v, void *c) { if (!v) { PyErr_SetString(PyExc_TypeError,"no del"); return -1; } p->x = (int)PyLong_AsLong(v) / (int)(size_t)c; return PyErr_Occurred() ? -1 : 0; }
static PyGetSetDef Pt_gs[] = { {"dbl",(getter)g_dbl,(setter)s_dbl,"twice",(void*)2}, {"trip",(getter)g_dbl,0,0,(void*)3}, {"__dict__",PyObject_GenericGetDict,PyObject_GenericSetDict}, {0}};
static PyNumberMethods Pt_num = { .nb_add = Pt_add, .nb_bool = (inquiry)Pt_bool };
static PySequenceMethods Pt_seq = { .sq_length = (lenfunc)Pt_len, .sq_item = (ssizeargfunc)Pt_item };
static PyTypeObject Pt_Type = { PyVarObject_HEAD_INIT(NULL,0) .tp_name = "tt.Pt", .tp_basicsize = sizeof(Pt), .tp_flags = Py_TPFLAGS_DEFAULT|Py_TPFLAGS_BASETYPE|Py_TPFLAGS_HAVE_GC,
 .tp_doc = "Pt(x=7)\n--\n\nA point.", .tp_init = (initproc)Pt_init, .tp_new = Pt_new, .tp_dealloc = (destructor)Pt_dealloc, .tp_traverse = (traverseproc)Pt_trav, .tp_clear = (inquiry)Pt_clear,
 .tp_repr = (reprfunc)Pt_repr, .tp_as_number = &Pt_num, .tp_as_sequence = &Pt_seq, .tp_hash = (hashfunc)Pt_hash, .tp_richcompare = (richcmpfunc)Pt_cmp, .tp_call = (ternaryfunc)Pt_call,
 .tp_methods = Pt_meths, .tp_members = Pt_mem, .tp_getset = Pt_gs, .tp_dictoffset = offsetof(Pt,dict), .tp_weaklistoffset = offsetof(Pt,weak) };
/* iterator */
typedef struct { PyObject_HEAD int n; } It;
static PyObject *It_next(It *i) { if (i->n <= 0) return 0; return PyLong_FromLong(i->n--); }
static PyTypeObject It_Type = { PyVarObject_HEAD_INIT(NULL,0) .tp_name = "tt.It", .tp_basicsize = sizeof(It), .tp_flags = Py_TPFLAGS_DEFAULT, .tp_iter = PyObject_SelfIter, .tp_iternext = (iternextfunc)It_next };
static PyObject *f_it(PyObject *m, PyObject *a) { It *i = PyObject_New(It,&It_Type); i->n = (int)PyLong_AsLong(a); return (PyObject*)i; }
/* heap type */
typedef struct { PyObject_HEAD vectorcallfunc vc; long v; } Hp;
static PyObject *hp_vc(PyObject *self, PyObject *const *a, size_t nf, PyObject *kn) { return Py_BuildValue("lnO", ((Hp*)self)->v, PyVectorcall_NARGS(nf), kn ? kn : Py_None); }
static int Hp_init(Hp *h, PyObject *a, PyObject *k) { h->vc = hp_vc; return PyArg_ParseTuple(a,"|l",&h->v) ? 0 : -1; }
static PyObject *Hp_def(PyObject *self, PyTypeObject *def, PyObject *const *a, Py_ssize_t n, PyObject *kn) { return Py_NewRef(def); }
static PyObject *Hp_str(Hp *h) { return PyUnicode_FromFormat("<%ld>", h->v); }
static void Hp_dealloc(PyObject *h) { PyTypeObject *t = Py_TYPE(h); freed += 100; t->tp_free(h); Py_DECREF(t); }
static PyMethodDef Hp_meths[] = {{"defcls",(PyCFunction)(void*)Hp_def,METH_METHOD|METH_FASTCALL|METH_KEYWORDS,0},{0}};
static PyMemberDef Hp_mem[] = {{"__vectorcalloffset__",T_PYSSIZET,offsetof(Hp,vc),READONLY},{"v",T_LONG,offsetof(Hp,v)},{0}};
static PyType_Slot Hp_slots[] = {{Py_tp_init,Hp_init},{Py_tp_str,Hp_str},{Py_tp_methods,Hp_meths},{Py_tp_members,Hp_mem},{Py_tp_call,PyVectorcall_Call},{Py_tp_dealloc,Hp_dealloc},{Py_tp_doc,"heap doc"},{0}};
static PyType_Spec Hp_spec = {"tt.Hp",sizeof(Hp),0,Py_TPFLAGS_DEFAULT|Py_TPFLAGS_BASETYPE|Py_TPFLAGS_HAVE_VECTORCALL,Hp_slots};
/* through the slots of any object */
static PyObject *f_slots(PyObject *m, PyObject *o) {
  PyTypeObject *t = Py_TYPE(o); PyObject *r = PyList_New(0);
#define P(e) { PyObject *v = (e); if (!v) { v = PyErr_GetRaisedException(); if (!v) v = Py_NewRef(Py_None); } PyList_Append(r,v); Py_DECREF(v); }
  if (t->tp_repr) P(t->tp_repr(o));
  if (t->tp_str) P(t->tp_str(o));
  if (t->tp_hash) { Py_hash_t h = t->tp_hash(o); if (h == -1 && PyErr_Occurred()) P(NULL) else P(PyLong_FromSsize_t(h)); }
  if (t->tp_as_number && t->tp_as_number->nb_add) P(t->tp_as_number->nb_add(o,o));
  if (t->tp_as_number && t->tp_as_number->nb_bool) P(PyLong_FromLong(t->tp_as_number->nb_bool(o)));
  if (t->tp_as_sequence && t->tp_as_sequence->sq_length) P(PyLong_FromSsize_t(t->tp_as_sequence->sq_length(o)));
  if (t->tp_as_mapping && t->tp_as_mapping->mp_length) P(PyLong_FromSsize_t(t->tp_as_mapping->mp_length(o)));
  if (t->tp_as_sequence && t->tp_as_sequence->sq_item) P(t->tp_as_sequence->sq_item(o,1));
  if (t->tp_richcompare) P(t->tp_richcompare(o,o,Py_EQ));
  if (t->tp_call) { PyObject *a = PyTuple_New(0); P(t->tp_call(o,a,0)); Py_DECREF(a); }
  return r; }
static PyObject *f_info(PyObject *m, PyObject *o) { PyTypeObject *t = (PyTypeObject*)o;
  return Py_BuildValue("snnkOnn", t->tp_name, t->tp_basicsize, t->tp_itemsize, t->tp_flags & 0xFFFFFFFFul & ~(Py_TPFLAGS_VALID_VERSION_TAG|(1ul<<12)|(1ul<<0)), t->tp_base ? (PyObject*)t->tp_base : Py_None, t->tp_dictoffset, t->tp_weaklistoffset); }
static PyObject *f_freed(PyObject *m, PyObject *u) { return PyLong_FromLong(freed); }
static PyObject *f_getx(PyObject *m, PyObject *o) { if (!PyObject_TypeCheck(o,&Pt_Type)) { PyErr_SetString(PyExc_TypeError,"not Pt"); return 0; } return PyLong_FromLong(((Pt*)o)->x); }
static PyObject *f_flags(PyObject *m, PyObject *f) { return Py_BuildValue("iO", PyCFunction_GET_FLAGS(f), PyCFunction_GET_SELF(f) ? PyCFunction_GET_SELF(f) : Py_None); }
static PyMethodDef fs[] = {{"it",f_it,METH_O,"it(n, /)\n--\n\nCount down."},{"slots",f_slots,METH_O,0},{"info",f_info,METH_O,0},{"freed",f_freed,METH_NOARGS,0},{"getx",f_getx,METH_O,0},{"flags",f_flags,METH_O,0},{0}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT,"tt",0,-1,fs};
PyMODINIT_FUNC PyInit_tt(void) {
  PyObject *m = PyModule_Create(&def); if (!m) return 0;
  if (PyType_Ready(&Pt_Type) < 0 || PyType_Ready(&It_Type) < 0) return 0;
  PyModule_AddObjectRef(m,"Pt",(PyObject*)&Pt_Type);
  PyObject *h = PyType_FromSpec(&Hp_spec); if (!h) return 0;
  PyModule_AddObject(m,"Hp",h); return m; }
