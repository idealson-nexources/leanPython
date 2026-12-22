/* Objects of a C type: the collector, weak references, their own buffer. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>

/* an object that the collector knows, with weak references and a buffer */
typedef struct { PyObject_HEAD PyObject *link; PyObject *weak; int exports; char data[8]; } Node;
static int alive = 0;
static int node_traverse(Node *n, visitproc visit, void *arg) { Py_VISIT(n->link); return 0; }
static int node_clear(Node *n) { Py_CLEAR(n->link); return 0; }
static void node_dealloc(Node *n) {
    PyObject_GC_UnTrack(n);
    if (n->weak) PyObject_ClearWeakRefs((PyObject *)n);
    node_clear(n); alive--; PyObject_GC_Del(n);
}
static PyObject *node_new(PyTypeObject *t, PyObject *a, PyObject *k) {
    Node *n = PyObject_GC_New(Node, t);
    if (!n) return NULL;
    n->link = NULL; n->weak = NULL; n->exports = 0; memcpy(n->data, "abcdefg", 8); alive++;
    PyObject_GC_Track(n);
    return (PyObject *)n;
}
static int node_getbuffer(Node *n, Py_buffer *v, int flags) {
    if (PyBuffer_FillInfo(v, (PyObject *)n, n->data, 7, 0, flags) < 0) return -1;
    n->exports++; return 0;
}
static void node_release(Node *n, Py_buffer *v) { n->exports--; }
static PyBufferProcs node_buffer = {(getbufferproc)node_getbuffer, (releasebufferproc)node_release};
static PyMemberDef node_members[] = {{"link", T_OBJECT, offsetof(Node, link)}, {"exports", T_INT, offsetof(Node, exports), READONLY}, {NULL}};
static PyTypeObject NodeType = {
    PyVarObject_HEAD_INIT(NULL, 0) .tp_name = "node.Node", .tp_basicsize = sizeof(Node), .tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_HAVE_GC,
    .tp_new = node_new, .tp_dealloc = (destructor)node_dealloc, .tp_traverse = (traverseproc)node_traverse, .tp_clear = (inquiry)node_clear,
    .tp_as_buffer = &node_buffer, .tp_members = node_members, .tp_weaklistoffset = offsetof(Node, weak),
};
static PyObject *count(PyObject *m, PyObject *a) { return PyLong_FromLong(alive); }

static PyMethodDef methods[] = {{"count", count, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "node", NULL, -1, methods};
PyMODINIT_FUNC PyInit_node(void) {
    if (PyType_Ready(&NodeType) < 0) return NULL;
    PyObject *m = PyModule_Create(&def);
    if (m) PyModule_AddObjectRef(m, "Node", (PyObject *)&NodeType);
    return m;
}
