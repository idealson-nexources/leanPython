"""Enumerations."""
import sys as _sys
from types import DynamicClassAttribute, MappingProxyType
from operator import or_ as _or

__all__ = ["EnumMeta", "EnumType", "Enum", "IntEnum", "StrEnum", "Flag", "IntFlag", "ReprEnum", "auto", "unique", "property", "member", "nonmember",
           "verify", "CONTINUOUS", "NAMED_FLAGS", "UNIQUE", "STRICT", "CONFORM", "EJECT", "KEEP", "global_enum"]

_property = property


class auto:
    def __init__(self, value=None):
        self.value = value

    def __repr__(self):
        return f"auto({self.value!r})"


class nonmember:
    def __init__(self, value):
        self.value = value


class member:
    def __init__(self, value):
        self.value = value


class property(DynamicClassAttribute):
    def __init__(self, fget=None, fset=None, fdel=None, doc=None):
        self.fget = fget

    def __set_name__(self, owner, name):
        self.name = name

    def __get__(self, obj, cls=None):
        if obj is None:
            m = cls._member_map_.get(self.name)
            if m is None:
                raise AttributeError(f"{cls!r} has no attribute {self.name!r}")
            return m
        return self.fget(obj)

    def __set__(self, obj, value):
        raise AttributeError(f"<enum {type(obj).__name__!r}> cannot set attribute {self.name!r}")


def _is_descriptor(o):
    return callable(o) and not isinstance(o, type) or hasattr(type(o), "__get__") or isinstance(o, (staticmethod, classmethod, _property)) or \
        hasattr(type(o), "__set__")


def _is_dunder(n):
    return len(n) > 4 and n[:2] == n[-2:] == "__" and n[2] != "_" and n[-3] != "_"


def _is_sunder(n):
    return len(n) > 2 and n[0] == n[-1] == "_" and n[1] != "_" and n[-2] != "_"


class _EnumDict(dict):
    def __init__(self, cls_name):
        super().__init__()
        self._names = []
        self._last = []
        self._ignore = []
        self._cls_name = cls_name

    def __setitem__(self, key, value):
        if _is_sunder(key):
            if key == "_ignore_":
                self._ignore = value.replace(",", " ").split() if isinstance(value, str) else list(value)
        elif _is_dunder(key) or key.startswith(f"_{self._cls_name}__") or key in self._ignore:
            pass
        elif isinstance(value, nonmember):
            value = value.value
        elif key in self._names:
            raise TypeError(f"{key!r} already defined as {self[key]!r}")
        elif isinstance(value, member) or not _is_descriptor(value):
            if isinstance(value, member):
                value = value.value
            if key in self:
                raise TypeError(f"{key!r} already defined as {self[key]!r}")
            single = isinstance(value, auto)
            vals = [value] if single else list(value) if type(value) is tuple and any(isinstance(v, auto) for v in value) else None
            if vals is not None:
                gen = self.get("_generate_next_value_") or self._gen
                if isinstance(gen, staticmethod):
                    gen = gen.__func__
                for i, v in enumerate(vals):
                    if isinstance(v, auto):
                        if v.value is None:
                            v.value = gen(key, 1, len(self._names), self._last[:])
                        vals[i] = v.value
                value = vals[0] if single else tuple(vals)
            self._names.append(key)
            self._last.append(value)
        super().__setitem__(key, value)

    def update(self, *a, **k):
        for m in a:
            for x, v in (m.items() if hasattr(m, "items") else m):
                self[x] = v
        for x, v in k.items():
            self[x] = v


def _data_type(bases):
    """Type mixed into the enum, or object; `None` as second value when it needs no `__new__`."""
    for b in bases:
        for c in b.__mro__:
            if c is object or isinstance(c, EnumType):
                continue
            if "__new__" in c.__dict__ or c in (int, str, float, bytes, tuple, frozenset):
                return c
            if "__dataclass_fields__" in c.__dict__:
                return c
    return object


def bin(num, max_bits=None):
    """Like the built-in, but with a sign bit set apart: 0b0 101 is 5, 0b1 011 is -5."""
    n = num.bit_length()
    digits = format(num if num >= 0 else num + (1 << n + 1), "b")
    if num >= 0:
        sign, digits = "0b0", digits.rjust(n, "0")
    else:
        sign, digits = "0b1", digits[1:]
    if max_bits is not None and len(digits) < max_bits:
        digits = digits.rjust(max_bits, sign[-1])
    return f"{sign} {digits}"


class EnumType(type):
    @classmethod
    def __prepare__(mcls, name, bases, **kw):
        d = _EnumDict(name)
        for b in bases:
            if isinstance(b, EnumType) and b._member_names_:
                raise TypeError(f"<enum {name!r}> cannot extend {b!r}")
        first = next((b for b in reversed(bases) if isinstance(b, EnumType)), None)
        d._gen = first._generate_next_value_ if first is not None else None
        return d

    def __new__(mcls, name, bases, ns, *, boundary=None, _simple=False, **kw):
        names = list(getattr(ns, "_names", []))
        members = {n: ns[n] for n in names}
        body = {k: v for k, v in ns.items() if k not in members and k != "_ignore_"}
        gen = body.get("_generate_next_value_")
        if gen is not None and not isinstance(gen, staticmethod):
            body["_generate_next_value_"] = staticmethod(gen)
        saved_hooks = {}
        user_new = body.pop("__new__", None) if bases else None
        if isinstance(user_new, staticmethod):
            user_new = user_new.__func__
        body["_member_names_"] = []
        body["_member_map_"] = {}
        body["_value2member_map_"] = {}
        body["_unhashable_"] = []
        dt = _data_type(bases)
        body["_member_type_"] = dt
        if "__reduce_ex__" not in body:
            body["__reduce_ex__"] = lambda self, proto: (self.__class__, (self._value_,))
        cls = super().__new__(mcls, name, bases, body, **kw)
        if boundary is not None or "_boundary_" not in cls.__dict__:
            cls._boundary_ = boundary or getattr(cls, "_boundary_", None)
        if bases:
            # enum methods win over those of a mixed-in type
            for n in ("__repr__", "__str__", "__format__"):
                if n not in body and getattr(cls, n) in (getattr(dt, n), getattr(object, n)):
                    type.__setattr__(cls, n, getattr(bases[-1], n))
        if user_new is None:
            for b in cls.__mro__[1:]:
                f = b.__dict__.get("_user_new_")
                if f is not None:
                    user_new = f.__func__ if isinstance(f, staticmethod) else f
                    break
        else:
            cls._user_new_ = staticmethod(user_new)
        is_flag = Flag is not None and issubclass(cls, Flag)
        mask = 0
        single = 0
        for n in names:
            value = members[n]
            args = value if isinstance(value, tuple) else (value,)
            if dt is tuple:
                args = (args,)
            if user_new is not None:
                m = user_new(cls, *args)
                if not hasattr(m, "_value_"):
                    m._value_ = value if dt is object else dt(*args)
            elif dt is object:
                m = object.__new__(cls)
                m._value_ = value
            elif "__dataclass_fields__" in dt.__dict__ and "__new__" not in dt.__dict__:
                m = object.__new__(cls)
                m._value_ = value
            else:
                m = dt.__new__(cls, *args)
                if not hasattr(m, "_value_"):
                    m._value_ = value if len(args) == 1 and type(value) is dt else dt(*args)
            v = m._value_
            m._name_ = n
            m.__objclass__ = cls
            m._sort_order_ = len(cls._member_names_)
            if "__init__" in cls.__dict__ or any("__init__" in c.__dict__ for c in cls.__mro__ if c not in (object, Enum) and not isinstance(c, EnumType) and c is not dt) \
                    or any("__init__" in c.__dict__ for c in cls.__mro__ if isinstance(c, EnumType) and c is not Enum) \
                    or "__dataclass_fields__" in getattr(dt, "__dict__", {}):
                m.__init__(*args)
                v = m._value_
            canon = None
            try:
                canon = cls._value2member_map_.get(v)
            except TypeError:
                for o in cls._member_map_.values():
                    if o._value_ == v:
                        canon = o
                        break
            if canon is not None:
                m = canon
            else:
                if is_flag and isinstance(v, int):
                    mask |= v
                    if v and v & (v - 1) == 0:
                        single |= v
                if not is_flag or not isinstance(v, int) or (v and v & (v - 1) == 0):
                    cls._member_names_.append(n)
                try:
                    cls._value2member_map_[v] = m
                except TypeError:
                    cls._unhashable_.append(v)
            cls._member_map_[n] = m
            type.__setattr__(cls, n, m)
        if bases:
            # members exist from here on: calling the class looks them up
            type.__setattr__(cls, "__new__", staticmethod(_lookup))
        if is_flag:
            cls._flag_mask_ = mask
            cls._singles_mask_ = single
        return cls

    def __call__(cls, value=_sys, names=None, *values, module=None, qualname=None, type=None, start=1, boundary=None):
        if cls._member_map_ or names is None:
            if value is _sys:
                raise TypeError(f"{cls.__name__}.__new__() missing 1 required positional argument: 'value'")
            if values or (names is not None):
                value = (value, names) + values
            return cls.__new__(cls, value)
        return cls._create_(value, names, module=module, type=type, start=start, boundary=boundary)

    def _create_(cls, name, names, *, module=None, type=None, start=1, boundary=None):
        bases = (cls,) if type is None else (type, cls)
        ns = EnumType.__prepare__(name, bases)
        if isinstance(names, str):
            names = names.replace(",", " ").split()
        last = []
        for i, item in enumerate(list(names.items()) if hasattr(names, "items") else list(names)):
            if isinstance(item, str):
                v = cls._generate_next_value_(item, start, i, last[:])
                last.append(v)
                item = (item, v)
            ns[item[0]] = item[1]
        ns["__module__"] = module or _sys._getframe(2).f_globals.get("__name__")
        return EnumType.__new__(EnumType if not hasattr(cls, "__class__") else cls.__class__, name, bases, ns, boundary=boundary)

    def __iter__(cls):
        return (cls._member_map_[n] for n in list(cls._member_names_))

    def __reversed__(cls):
        return (cls._member_map_[n] for n in reversed(cls._member_names_))

    def __len__(cls):
        return len(cls._member_names_)

    def __bool__(cls):
        return True

    def __contains__(cls, value):
        if isinstance(value, cls):
            return True
        try:
            return value in cls._value2member_map_ or value in cls._unhashable_
        except TypeError:
            return value in cls._unhashable_

    def __getitem__(cls, name):
        return cls._member_map_[name]

    @_property
    def __members__(cls):
        return MappingProxyType(cls._member_map_)

    def __repr__(cls):
        return f"<{'flag' if Flag is not None and issubclass(cls, Flag) else 'enum'} {cls.__name__!r}>"

    def __setattr__(cls, name, value):
        if name in cls.__dict__.get("_member_map_", {}):
            raise AttributeError(f"cannot reassign member {name!r}")
        super().__setattr__(name, value)

    def __delattr__(cls, name):
        if name in cls.__dict__.get("_member_map_", {}):
            raise AttributeError(f"{cls.__name__!r} cannot delete member {name!r}.")
        super().__delattr__(name)


EnumMeta = EnumType
Flag = None


class Enum(metaclass=EnumType):
    @staticmethod
    def _generate_next_value_(name, start, count, last_values):
        if not last_values:
            return start
        try:
            return sorted(last_values)[-1] + 1
        except TypeError:
            raise TypeError("unable to sort non-numeric values") from None

    def __new__(cls, value):
        if type(value) is cls:
            return value
        try:
            m = cls._value2member_map_.get(value)
            if m is not None:
                return m
        except TypeError:
            pass
        for m in cls._member_map_.values():
            if m._value_ == value:
                return m
        if not cls._member_map_:
            raise TypeError(f"{cls!r} has no members defined")
        try:
            exc = None
            r = cls._missing_(value)
        except Exception as e:
            exc = e
            r = None
        if isinstance(r, cls):
            return r
        ve = ValueError(f"{value!r} is not a valid {cls.__qualname__}")
        if r is None and exc is None:
            raise ve
        if exc is None:
            exc = TypeError(f"error in {cls.__name__}._missing_: returned {r!r} instead of None or a valid member")
        if not isinstance(exc, ValueError):
            exc.__context__ = ve
        raise exc

    def __init__(self, *args, **kw):
        pass

    @classmethod
    def _missing_(cls, value):
        return None

    def __repr__(self):
        v = self._value_
        return f"<{type(self).__name__}.{self._name_}: {v!r}>"

    def __str__(self):
        return f"{type(self).__name__}.{self._name_}"

    def __dir__(self):
        return ["name", "value"]

    def __format__(self, spec):
        return str.__format__(str(self), spec)

    def __hash__(self):
        return hash(self._name_)

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self

    @property
    def name(self):
        return self._name_

    @property
    def value(self):
        return self._value_


_lookup = Enum.__dict__["__new__"]
_lookup = _lookup.__func__ if isinstance(_lookup, staticmethod) else _lookup


class ReprEnum(Enum):
    pass


class IntEnum(int, ReprEnum):
    __str__ = int.__repr__
    __format__ = int.__format__


class StrEnum(str, ReprEnum):
    def __new__(cls, *values):
        if len(values) > 3:
            raise TypeError(f"too many arguments for str(): {values!r}")
        if not isinstance(values[0], str):
            raise TypeError(f"{values[0]!r} is not a string")
        v = str(*values)
        m = str.__new__(cls, v)
        m._value_ = v
        return m
    __str__ = str.__str__
    __format__ = str.__format__

    @staticmethod
    def _generate_next_value_(name, start, count, last_values):
        return name.lower()


class _Boundary(Enum):
    STRICT = "strict"
    CONFORM = "conform"
    EJECT = "eject"
    KEEP = "keep"


FlagBoundary = _Boundary
STRICT, CONFORM, EJECT, KEEP = _Boundary


class Flag(Enum):
    _boundary_ = STRICT

    @staticmethod
    def _generate_next_value_(name, start, count, last_values):
        if not last_values:
            return start if start is not None else 1
        return 2 ** max(last_values).bit_length()

    @classmethod
    def _missing_(cls, value):
        if not isinstance(value, int):
            raise ValueError(f"{value!r} is not a valid {cls.__qualname__}")
        mask = cls._flag_mask_
        all_bits = 2 ** mask.bit_length() - 1
        if value < 0:
            value = max(all_bits + 1, 2 ** value.bit_length()) + value if cls._boundary_ in (KEEP,) else all_bits + 1 + value & mask
        unknown = value & ~mask
        if unknown:
            if cls._boundary_ is STRICT:
                w = max(value.bit_length(), mask.bit_length())
                raise ValueError(f"{cls!r} invalid value {value!r}\n    given {bin(value, w)}\n  allowed {bin(mask, w)}")
            if cls._boundary_ is CONFORM:
                value &= mask
            elif cls._boundary_ is EJECT:
                return value
        got = cls._value2member_map_.get(value)
        if got is not None:
            return got
        if cls._member_type_ is object:
            m = object.__new__(cls)
        else:
            m = cls._member_type_.__new__(cls, value)
        m._value_ = value
        names = [x._name_ for x in cls._decompose(value)]
        rest = value & ~mask
        m._name_ = ("|".join(names) + (f"|{rest}" if rest else "")) if names else None
        return cls._value2member_map_.setdefault(value, m)

    @classmethod
    def _decompose(cls, value):
        return [cls._member_map_[n] for n in cls._member_names_ if cls._member_map_[n]._value_ & value]

    def __contains__(self, other):
        if not isinstance(other, self.__class__):
            raise TypeError(f"unsupported operand type(s) for 'in': {type(other).__qualname__!r} and {self.__class__.__qualname__!r}")
        return other._value_ & self._value_ == other._value_

    def __iter__(self):
        return iter(self._decompose(self._value_))

    def __len__(self):
        return self._value_.bit_count()

    def __repr__(self):
        c = type(self).__name__
        if self._name_ is None:
            return f"<{c}: {self._value_!r}>"
        return f"<{c}.{self._name_}: {self._value_!r}>"

    def __str__(self):
        c = type(self).__name__
        return f"{c}({self._value_!r})" if self._name_ is None else f"{c}.{self._name_}"

    def __bool__(self):
        return bool(self._value_)

    def _other(self, o):
        if isinstance(o, self.__class__):
            return o._value_
        if self._member_type_ is not object and isinstance(o, self._member_type_):
            return o
        return NotImplemented

    def __or__(self, o):
        v = self._other(o)
        return v if v is NotImplemented else self.__class__(self._value_ | v)

    def __and__(self, o):
        v = self._other(o)
        return v if v is NotImplemented else self.__class__(self._value_ & v)

    def __xor__(self, o):
        v = self._other(o)
        return v if v is NotImplemented else self.__class__(self._value_ ^ v)

    def __invert__(self):
        if self._boundary_ in (EJECT, KEEP):
            return self.__class__(~self._value_)
        return self.__class__(self._singles_mask_ & ~self._value_)
    __ror__ = __or__
    __rand__ = __and__
    __rxor__ = __xor__
    __hash__ = Enum.__hash__


class IntFlag(int, ReprEnum, Flag, boundary=KEEP):
    __str__ = int.__repr__
    __format__ = int.__format__
    __or__ = __ror__ = Flag.__or__
    __and__ = __rand__ = Flag.__and__
    __xor__ = __rxor__ = Flag.__xor__
    __invert__ = Flag.__invert__
    __bool__ = Flag.__bool__
    __contains__ = Flag.__contains__
    __len__ = Flag.__len__
    __iter__ = Flag.__iter__


def unique(enumeration):
    dup = [(n, m._name_) for n, m in enumeration._member_map_.items() if n != m._name_]
    if dup:
        raise ValueError(f"duplicate values found in {enumeration!r}: {', '.join(f'{a} -> {n}' for a, n in dup)}")
    return enumeration


class EnumCheck(StrEnum):
    CONTINUOUS = "no skipped integer values"
    NAMED_FLAGS = "multi-flag aliases may not contain unnamed flags"
    UNIQUE = "one name per value"


CONTINUOUS, NAMED_FLAGS, UNIQUE = EnumCheck


class verify:
    def __init__(self, *checks):
        self.checks = checks

    def __call__(self, e):
        for c in self.checks:
            if c is UNIQUE:
                unique(e)
            elif c is CONTINUOUS:
                vals = sorted(m._value_ for m in e)
                missing = [i for i in range(vals[0], vals[-1] + 1) if i not in vals]
                if missing:
                    raise ValueError(f"invalid enum {e.__name__!r}: missing values {', '.join(map(str, missing))}")
        return e


def _is_single_bit(n):
    return n != 0 and n & (n - 1) == 0


def global_enum_repr(self):
    m = self.__class__.__module__.rsplit(".", 1)[-1]
    return f"{m}.{self._name_}"


def global_flag_repr(self):
    m = self.__class__.__module__.rsplit(".", 1)[-1]
    n = self.__class__.__name__
    if self._name_ is None:
        return f"{m}.{n}({self._value_})"
    if _is_single_bit(self._value_):
        return f"{m}.{self._name_}"
    if self._boundary_ is not FlagBoundary.KEEP:
        return "|".join(f"{m}.{x}" for x in self._name_.split("|"))
    return "|".join(x if x[0].isdigit() else f"{m}.{x}" for x in self._name_.split("|"))


def global_str(self):
    return f"{self.__class__.__name__}({self._value_!r})" if self._name_ is None else self._name_


def global_enum(cls, update_str=False):
    type.__setattr__(cls, "__repr__", global_flag_repr if issubclass(cls, Flag) else global_enum_repr)
    if not issubclass(cls, ReprEnum) or update_str:
        type.__setattr__(cls, "__str__", global_str)
    _sys.modules[cls.__module__].__dict__.update(cls._member_map_)
    return cls
