/* A list or a dict made in C, given to the interpreter in many ways: leak2.py. */
#include <Python.h>
static PyObject* L(void){PyObject*l=PyList_New(0);PyObject*x=PyUnicode_FromString("ab");PyList_Append(l,x);Py_DECREF(x);return l;}
static PyObject* D(PyObject*v){PyObject*d=PyDict_New();PyDict_SetItemString(d,"c",v);Py_DECREF(v);return d;}
static PyObject* run(PyObject*s,PyObject*a){int m;PyObject*f=0,*r=0,*v,*o;if(!PyArg_ParseTuple(a,"i|O",&m,&f))return 0;
 switch(m){
 case 0:{v=L();o=PyUnicode_FromString("");r=PyUnicode_Join(o,v);Py_DECREF(o);Py_DECREF(v);return r;}
 case 1:v=L();r=PyObject_Repr(v);Py_DECREF(v);return r;
 case 2:v=L();r=PyObject_CallOneArg(f,v);Py_DECREF(v);return r;
 case 3:v=L();PyObject_SetAttrString(f,"x",v);Py_DECREF(v);Py_RETURN_NONE;
 case 4:return D(D(PyFloat_FromDouble(1.5)));
 case 5:return D(D(PyUnicode_FromString("abc")));
 case 6:return D(PyFloat_FromDouble(1.5));
 case 7:{v=L();r=PyList_AsTuple(v);Py_DECREF(v);return r;}
 case 8:{v=L();r=PyObject_Str(v);Py_DECREF(v);return r;}
 case 9:{v=L();Py_ssize_t n=PyObject_Length(v);Py_DECREF(v);return PyLong_FromSsize_t(n);}
 case 10:{v=PyDict_New();r=PyObject_CallOneArg(f,v);Py_DECREF(v);return r;}
 case 11:{v=L();o=PyObject_GetIter(v);r=PyIter_Next(o);Py_DECREF(o);Py_DECREF(v);return r;}
 case 12:{v=L();r=PySequence_GetSlice(v,0,1);Py_DECREF(v);return r;}
 case 13:{v=PySet_New(0);r=D(v);return r;}
 case 14:{o=D(PyLong_FromLong(1));v=PyDict_Copy(o);Py_DECREF(o);return v;}
 case 15:{v=L();PyList_Sort(v);Py_DECREF(v);Py_RETURN_NONE;}
 case 16:{o=D(L());Py_DECREF(o);Py_RETURN_NONE;}
 case 17:{v=PyList_New(0);r=PyObject_CallMethod(v,"append","i",5);Py_DECREF(v);return r;}
 case 18:{v=PyDict_New();o=PyDict_New();PyDict_Update(v,o);Py_DECREF(o);return v;}
 case 19:{v=L();PyErr_SetObject(PyExc_ValueError,v);Py_DECREF(v);return 0;}
 case 20:{v=D(PyLong_FromLong(1));PyErr_SetObject(PyExc_ValueError,v);Py_DECREF(v);return 0;}
 case 21:{v=PyList_New(0);r=PyTuple_Pack(1,v);Py_DECREF(v);return r;}
 case 22:{v=L();r=PyObject_RichCompare(v,v,Py_EQ);Py_DECREF(v);return r;}
 case 23:{v=L();r=PySequence_Tuple(v);Py_DECREF(v);return r;}
 case 24:{v=L();r=PyObject_GetItem(v,o=PyLong_FromLong(0));Py_DECREF(v);return r;}
 } Py_RETURN_NONE;}
static PyMethodDef m[]={{"run",run,METH_VARARGS,0},{0}};static struct PyModuleDef M={PyModuleDef_HEAD_INIT,"leak2",0,-1,m};PyMODINIT_FUNC PyInit_leak2(void){return PyModule_Create(&M);}
