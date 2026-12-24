# `__doc__` of a class whose dictionary has it for the instances.
import collections
import functools
import inspect
import types


def about(c):
    d = c.__doc__
    return (type(d).__name__, d.splitlines()[0] if isinstance(d, str) else None, type(c.__dict__["__doc__"]).__name__)


for c in (property, types.FunctionType, types.MethodType, types.BuiltinFunctionType, types.GetSetDescriptorType, types.MemberDescriptorType,
          types.MethodDescriptorType, types.WrapperDescriptorType, types.MethodWrapperType, types.ClassMethodDescriptorType, classmethod, staticmethod,
          functools.partial, functools.cached_property, int, type, object, types.ModuleType, types.GenericAlias):
    print(c.__name__, *about(c))
print(property.__doc__)
print(inspect.getdoc(property) == inspect.cleandoc(property.__doc__))
print(property.__dict__["__doc__"])


class P(property):
    "a kind of property"


class Q(property):
    pass


def f(self):
    "the function"


print(P.__doc__, "|", P(f).__doc__, "|", P(doc="given").__doc__, "|", P().__doc__)
print(Q.__doc__, "|", Q(f).__doc__, "|", Q(doc="given").__doc__, "|", Q().__doc__)
print(property(f).__doc__, "|", property(f, doc="given").__doc__, "|", property().__doc__)
p = property(f)
p.__doc__ = "changed"
print(p.__doc__, "|", property.__dict__["__doc__"].__get__(p), "|", property.__doc__ == p.__doc__)
N = collections.namedtuple("N", "a b")
print(N.a.__doc__, "|", type(type(N.a).__doc__).__name__, type(type(N.a).__dict__["__doc__"]).__name__)
for c in (property, P):
    try:
        c.__doc__ = "new"
    except TypeError as e:
        print(e)
    else:
        print(c.__doc__)
