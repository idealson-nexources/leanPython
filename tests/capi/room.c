/* What the objects that C makes take, and dicts that Lean learns of late. */
#include <Python.h>
#ifdef __APPLE__
#include <mach/mach.h>
static Py_ssize_t now(void) { task_vm_info_data_t i; mach_msg_type_number_t n = TASK_VM_INFO_COUNT; return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&i, &n) ? 0 : i.phys_footprint; }
#else
#include <unistd.h>
static Py_ssize_t now(void) { long all, r = 0; FILE *f = fopen("/proc/self/statm", "r"); if (f) { if (fscanf(f, "%ld %ld", &all, &r) != 2) r = 0; fclose(f); } return r * sysconf(_SC_PAGESIZE); }
#endif

#define MOST 200000
static PyObject *held[MOST];
static Py_ssize_t num;
static PyObject *one(int k, Py_ssize_t i) {
    char b[32]; PyObject *o; sprintf(b, "s%09zd", i);
    switch (k) {
    case 0: return PyDict_New();
    case 1: return _PyDict_NewPresized(0);
    case 2: o = PyDict_New(); if (o && PyDict_SetItemString(o, "k", Py_None)) Py_CLEAR(o); return o;
    case 3: return PyList_New(0);
    case 4: o = PyList_New(1); if (o) PyList_SET_ITEM(o, 0, Py_NewRef(Py_None)); return o;
    case 5: o = PyTuple_New(1); if (o) PyTuple_SET_ITEM(o, 0, Py_NewRef(Py_None)); return o;
    case 6: return PyUnicode_FromString(b);
    case 7: return PyBytes_FromString(b);
    case 8: return PyLong_FromSsize_t(1000 + i);
    default: return PyFloat_FromDouble(i + 0.5);
    }
}
static PyObject *drop(PyObject *m, PyObject *a) { while (num > 0) Py_CLEAR(held[--num]); Py_RETURN_NONE; }
/* make(kind, n): n objects that only C has */
static PyObject *make(PyObject *m, PyObject *a) {
    int k; Py_ssize_t n; if (!PyArg_ParseTuple(a, "in", &k, &n)) return NULL;
    for (num = 0; num < n && num < MOST; num++) if (!(held[num] = one(k, num))) return NULL;
    Py_RETURN_NONE;
}
/* the same objects in a list */
static PyObject *give(PyObject *m, PyObject *a) {
    PyObject *l = PyList_New(num); if (!l) return NULL;
    for (Py_ssize_t i = 0; i < num; i++) { PyList_SET_ITEM(l, i, held[i]); held[i] = NULL; }
    num = 0; return l;
}
static PyObject *memory(PyObject *m, PyObject *a) { return PyLong_FromSsize_t(now()); }

static uint64_t version(PyObject *d) { return ((PyDictObject *)d)->ma_version_tag; }
/* sizes(f, objects): what the blocks of dicts and sets say before f(*objects), after it, and whether the number of a dict changed */
static PyObject *sizes(PyObject *m, PyObject *a) {
    PyObject *f, *l, *out = PyList_New(0); if (!PyArg_ParseTuple(a, "OO!", &f, &PyTuple_Type, &l)) return NULL;
    Py_ssize_t n = PyTuple_GET_SIZE(l); uint64_t was[300] = {0}; Py_ssize_t had[300]; if (n > 300) return PyErr_Format(PyExc_ValueError, "too many");
#define SIZE(o) (PyDict_Check(o) ? PyDict_GET_SIZE(o) : PySet_GET_SIZE(o))
    for (Py_ssize_t i = 0; i < n; i++) { PyObject *o = PyTuple_GET_ITEM(l, i); had[i] = SIZE(o); if (PyDict_Check(o)) was[i] = version(o); }
    PyObject *r = PyObject_CallObject(f, l); if (!r) return NULL; Py_DECREF(r);
    for (Py_ssize_t i = 0; i < n; i++) {
        PyObject *o = PyTuple_GET_ITEM(l, i), *t = Py_BuildValue("nnO", had[i], SIZE(o), PyDict_Check(o) ? (version(o) != was[i] ? Py_True : Py_False) : Py_None);
        PyList_Append(out, t); Py_DECREF(t);
    }
    return out;
}
/* fresh(what, x): one function of the C API on a dict that was just made */
static PyObject *fresh(PyObject *m, PyObject *a) {
    int w; PyObject *x, *r = NULL, *k, *v; Py_ssize_t pos = 0; if (!PyArg_ParseTuple(a, "iO", &w, &x)) return NULL;
    PyObject *d = PyDict_New(); int c = 0;
    switch (w) {
    case 0: r = PyDict_GetItemWithError(d, x); r = r ? Py_NewRef(r) : PyErr_Occurred() ? NULL : PyUnicode_FromString("none"); break;
    case 1: c = PyDict_Contains(d, x); break;
    case 2: r = PyLong_FromSsize_t(PyDict_Size(d)); break;
    case 3: c = PyDict_Next(d, &pos, &k, &v); break;
    case 4: r = PyDict_Copy(d); break;
    case 5: r = PyObject_Repr(d); break;
    case 6: c = PyObject_IsTrue(d); break;
    case 7: r = Py_XNewRef(PyDict_SetDefault(d, x, Py_None)); break;
    case 8: c = PyDict_Merge(d, x, 1); if (c == 0) r = PyLong_FromSsize_t(PyDict_GET_SIZE(d)); break;
    case 9: c = PyDict_Merge(x, d, 1); break;
    case 10: k = PyTuple_New(0); r = PyObject_Call(x, k, d); Py_DECREF(k); break;
    case 11: PyDict_Clear(d); break;
    case 12: c = PyDict_DelItem(d, x); break;
    case 13: r = PyDict_Keys(d); break;
    case 14: r = PyObject_CallOneArg(x, d); break;
    case 15: c = PyObject_SetItem(d, x, x); if (c == 0) r = Py_BuildValue("nO", PyDict_GET_SIZE(d), PyDict_GetItemWithError(d, x)); break;
    case 16: r = PyObject_GetIter(d); if (r) { v = PyIter_Next(r); Py_SETREF(r, PyBool_FromLong(v != NULL)); Py_XDECREF(v); } break;
    case 17: r = PyBool_FromLong(version(d) != 0 && Py_REFCNT(d) == 1 && Py_TYPE(d) == &PyDict_Type && PyDict_CheckExact(d) && PyDict_GET_SIZE(d) == 0); break;
    case 18: c = PyList_Append(x, d); if (c == 0) c = PyDict_SetItemString(d, "after", Py_None); break;
    case 19: r = PyObject_RichCompare(d, x, Py_EQ); break;
    case 20: r = PyObject_CallMethod(d, "setdefault", "Oi", x, 5); if (r) Py_SETREF(r, Py_BuildValue("On", r, PyDict_GET_SIZE(d))); break;
    case 21: k = PyTuple_New(0); r = PyDict_Type.tp_new(&PyDict_Type, k, NULL); Py_DECREF(k); if (r) c = PyDict_SetItem(r, x, x); break;
    case 22: k = PyDict_New(); PyDict_SetItemString(k, "d", d); r = Py_NewRef(PyDict_GetItemString(k, "d")); c = r != d; Py_SETREF(r, Py_BuildValue("iO", c, r)); Py_DECREF(k); break;
    case 23: r = PyObject_Str((PyObject *)Py_TYPE(d)); break;
    }
    Py_DECREF(d);
    if (r) return r;
    return PyErr_Occurred() ? NULL : PyLong_FromLong(c);
}
/* loop(x): a dict that has itself and `x` */
static PyObject *loop(PyObject *m, PyObject *x) {
    PyObject *d = PyDict_New(); int r = PyDict_SetItemString(d, "me", d) || PyDict_SetItemString(d, "x", x); Py_DECREF(d);
    return r ? NULL : Py_NewRef(Py_None);
}
/* apart(f): the dict of C goes while f(dict) has changed it */
static PyObject *other;
static PyObject *apart(PyObject *m, PyObject *f) { other = PyDict_New(); PyObject *r = PyObject_CallOneArg(f, other); Py_CLEAR(other); return r; }
static PyObject *let_go(PyObject *m, PyObject *a) { Py_ssize_t n = other ? PyDict_GET_SIZE(other) : -1; Py_CLEAR(other); return PyLong_FromSsize_t(n); }

static PyMethodDef f[] = {{"make", make, METH_VARARGS, 0}, {"drop", drop, METH_NOARGS, 0}, {"give", give, METH_NOARGS, 0}, {"memory", memory, METH_NOARGS, 0},
    {"sizes", sizes, METH_VARARGS, 0}, {"fresh", fresh, METH_VARARGS, 0}, {"loop", loop, METH_O, 0}, {"apart", apart, METH_O, 0}, {"let_go", let_go, METH_NOARGS, 0}, {0}};
static struct PyModuleDef d = {PyModuleDef_HEAD_INIT, "room", 0, -1, f};
PyMODINIT_FUNC PyInit_room(void) { return PyModule_Create(&d); }
