"""Inspection of live objects."""
import types
import enum as _enum

CO_VARARGS, CO_VARKEYWORDS, CO_GENERATOR, CO_COROUTINE, CO_ASYNC_GENERATOR = 4, 8, 32, 128, 512


def ismodule(o): return isinstance(o, types.ModuleType)
def isclass(o): return isinstance(o, type)
def ismethod(o): return isinstance(o, types.MethodType)
def isfunction(o): return isinstance(o, types.FunctionType)
def isbuiltin(o): return isinstance(o, types.BuiltinFunctionType)
def isroutine(o): return ismethod(o) or isfunction(o) or isbuiltin(o)
def isgenerator(o): return isinstance(o, types.GeneratorType)
def iscoroutine(o): return isinstance(o, types.CoroutineType)
def isasyncgen(o): return isinstance(o, types.AsyncGeneratorType)
def isawaitable(o): return iscoroutine(o) or hasattr(type(o), "__await__")
def isabstract(o): return isinstance(o, type) and bool(getattr(o, "__abstractmethods__", None))
def isdatadescriptor(o): return not isclass(o) and (hasattr(type(o), "__set__") or isinstance(o, property))


def _flags(f):
    while isinstance(f, types.MethodType):
        f = f.__func__
    while type(f).__name__ == "partial":
        f = f.func
    return f.__code__.co_flags if isfunction(f) else 0


def isgeneratorfunction(f): return bool(_flags(f) & CO_GENERATOR)
def iscoroutinefunction(f): return bool(_flags(f) & CO_COROUTINE)
def isasyncgenfunction(f): return bool(_flags(f) & CO_ASYNC_GENERATOR)


GEN_CREATED, GEN_RUNNING, GEN_SUSPENDED, GEN_CLOSED = "GEN_CREATED", "GEN_RUNNING", "GEN_SUSPENDED", "GEN_CLOSED"


def getgeneratorstate(g):
    from _tools import gen_state
    return {"created": GEN_CREATED, "running": GEN_RUNNING, "suspended": GEN_SUSPENDED}.get(gen_state(g), GEN_CLOSED)


def getcoroutinestate(c):
    return getgeneratorstate(c).replace("GEN_", "CORO_")


class _empty:
    pass


class _ParameterKind(_enum.IntEnum):
    POSITIONAL_ONLY = 0
    POSITIONAL_OR_KEYWORD = 1
    VAR_POSITIONAL = 2
    KEYWORD_ONLY = 3
    VAR_KEYWORD = 4

    @property
    def description(self):
        return self.name.lower().replace("_", " ")

    def __str__(self):
        return self.name


def formatannotation(a, base_module=None):
    import typing
    return a if isinstance(a, str) and False else repr(a) if isinstance(a, str) else typing._type_repr(a)


class Parameter:
    empty = _empty
    POSITIONAL_ONLY, POSITIONAL_OR_KEYWORD, VAR_POSITIONAL, KEYWORD_ONLY, VAR_KEYWORD = _ParameterKind

    def __init__(self, name, kind, *, default=_empty, annotation=_empty):
        self.name, self.kind, self.default, self.annotation = name, _ParameterKind(kind), default, annotation

    def replace(self, *, name=None, kind=None, default=None, annotation=None):
        return Parameter(name or self.name, self.kind if kind is None else kind, default=self.default if default is None else default,
                         annotation=self.annotation if annotation is None else annotation)

    def __str__(self):
        s = self.name
        if self.annotation is not _empty:
            s += ": " + formatannotation(self.annotation)
        if self.default is not _empty:
            s += (" = " if self.annotation is not _empty else "=") + repr(self.default)
        return "*" + s if self.kind == 2 else "**" + s if self.kind == 4 else s

    def __repr__(self):
        return f'<Parameter "{self}">'

    def __eq__(self, o):
        return isinstance(o, Parameter) and (self.name, self.kind, self.default, self.annotation) == (o.name, o.kind, o.default, o.annotation)

    def __hash__(self):
        return hash((self.name, self.kind))


class BoundArguments:
    def __init__(self, signature, arguments):
        self.signature, self.arguments = signature, arguments

    @property
    def args(self):
        out = []
        for n, p in self.signature.parameters.items():
            if p.kind >= 3 or (n not in self.arguments and p.kind != 2):
                break
            if p.kind == 2:
                out.extend(self.arguments.get(n, ()))
            else:
                out.append(self.arguments[n])
        return tuple(out)

    @property
    def kwargs(self):
        out = {}
        started = False
        for n, p in self.signature.parameters.items():
            if p.kind == 4:
                out.update(self.arguments.get(n, {}))
            elif p.kind == 3 or started:
                if n in self.arguments:
                    out[n] = self.arguments[n]
            elif n not in self.arguments and p.kind != 2:
                started = True
        return out

    def apply_defaults(self):
        new = {}
        for n, p in self.signature.parameters.items():
            if n in self.arguments:
                new[n] = self.arguments[n]
            elif p.default is not _empty:
                new[n] = p.default
            elif p.kind == 2:
                new[n] = ()
            elif p.kind == 4:
                new[n] = {}
        self.arguments = new

    def __repr__(self):
        return f"<BoundArguments ({', '.join(f'{k}={v!r}' for k, v in self.arguments.items())})>"


class Signature:
    empty = _empty

    def __init__(self, parameters=None, *, return_annotation=_empty, __validate_parameters__=True):
        self.parameters = types.MappingProxyType({p.name: p for p in parameters or ()})
        self.return_annotation = return_annotation

    @classmethod
    def from_callable(cls, f, **kw):
        return signature(f)

    def replace(self, *, parameters=None, return_annotation=None):
        return Signature(self.parameters.values() if parameters is None else parameters,
                         return_annotation=self.return_annotation if return_annotation is None else return_annotation)

    def _bind(self, args, kw, partial):
        out = {}
        args = list(args)
        kw = dict(kw)
        ps = list(self.parameters.values())
        for p in ps:
            if p.kind <= 1:
                if args:
                    if p.name in kw and p.kind == 1:
                        raise TypeError(f"multiple values for argument {p.name!r}")
                    out[p.name] = args.pop(0)
                elif p.kind == 1 and p.name in kw:
                    out[p.name] = kw.pop(p.name)
                elif p.default is _empty and not partial:
                    raise TypeError(f"missing a required argument: {p.name!r}")
            elif p.kind == 2:
                if args:
                    out[p.name] = tuple(args)
                    args = []
            elif p.kind == 3:
                if p.name in kw:
                    out[p.name] = kw.pop(p.name)
                elif p.default is _empty and not partial:
                    raise TypeError(f"missing a required argument: {p.name!r}")
            elif kw:
                out[p.name] = kw
                kw = {}
        if args:
            raise TypeError("too many positional arguments")
        if kw:
            raise TypeError(f"got an unexpected keyword argument {next(iter(kw))!r}")
        return BoundArguments(self, out)

    def bind(self, /, *args, **kw):
        return self._bind(args, kw, False)

    def bind_partial(self, /, *args, **kw):
        return self._bind(args, kw, True)

    def __str__(self):
        out = []
        pos = star = False
        for p in self.parameters.values():
            if p.kind == 0:
                pos = True
            elif pos:
                out.append("/")
                pos = False
            if p.kind == 2:
                star = True
            elif p.kind == 3 and not star:
                out.append("*")
                star = True
            out.append(str(p))
        if pos:
            out.append("/")
        r = "(" + ", ".join(out) + ")"
        return r if self.return_annotation is _empty else f"{r} -> {formatannotation(self.return_annotation)}"

    def __repr__(self):
        return f"<Signature {self}>"

    def __eq__(self, o):
        return isinstance(o, Signature) and dict(self.parameters) == dict(o.parameters) and self.return_annotation == o.return_annotation


def _from_function(f):
    c = f.__code__
    names = c.co_varnames
    ann = f.__annotations__
    n, k = c.co_argcount, c.co_kwonlyargcount
    defs = f.__defaults__ or ()
    kwd = f.__kwdefaults__ or {}
    ps = []
    for i in range(n):
        j = i - (n - len(defs))
        ps.append(Parameter(names[i], 0 if i < c.co_posonlyargcount else 1, default=defs[j] if j >= 0 else _empty, annotation=ann.get(names[i], _empty)))
    i = n + k
    if c.co_flags & 4:
        ps.append(Parameter(names[i], 2, annotation=ann.get(names[i], _empty)))
        i += 1
    for m in names[n:n + k]:
        ps.append(Parameter(m, 3, default=kwd.get(m, _empty), annotation=ann.get(m, _empty)))
    if c.co_flags & 8:
        ps.append(Parameter(names[i], 4, annotation=ann.get(names[i], _empty)))
    return Signature(ps, return_annotation=ann.get("return", _empty))


def signature(f, *, follow_wrapped=True, globals=None, locals=None, eval_str=False):
    if not callable(f):
        raise TypeError(f"{f!r} is not a callable object")
    s = getattr(f, "__signature__", None)
    if s is not None:
        return s
    if ismethod(f):
        s = signature(f.__func__)
        return s.replace(parameters=list(s.parameters.values())[1:])
    if follow_wrapped and hasattr(f, "__wrapped__"):
        return signature(f.__wrapped__)
    if isfunction(f):
        s = _from_function(f)
        if eval_str:
            import typing
            h = typing.get_type_hints(f, globals, locals, include_extras=True)
            s = Signature([p.replace(annotation=h.get(p.name, _empty)) for p in s.parameters.values()], return_annotation=h.get("return", _empty))
        return s
    if type(f).__name__ == "partial":
        s = signature(f.func)
        ps = list(s.parameters.values())[len(f.args):]
        out = []
        for p in ps:
            if p.name in f.keywords:
                p = p.replace(default=f.keywords[p.name], kind=3)
            elif any(q.kind == 3 for q in out) and p.kind == 1:
                p = p.replace(kind=3)
            out.append(p)
        return s.replace(parameters=out)
    if isinstance(f, type):
        for c in f.__mro__:
            for n in ("__init__", "__new__"):
                g = c.__dict__.get(n)
                g = getattr(g, "__func__", g)
                if isfunction(g):
                    s = _from_function(g)
                    return s.replace(parameters=list(s.parameters.values())[1:], return_annotation=_empty)
        return Signature()
    c = getattr(type(f), "__call__", None)
    if isfunction(c):
        s = _from_function(c)
        return s.replace(parameters=list(s.parameters.values())[1:])
    raise ValueError(f"no signature found for builtin {f!r}")


from collections import namedtuple as _nt
FullArgSpec = _nt("FullArgSpec", "args varargs varkw defaults kwonlyargs kwonlydefaults annotations")
FrameInfo = _nt("FrameInfo", "frame filename lineno function code_context index")


def getfullargspec(f):
    s = signature(f)
    ps = list(s.parameters.values())
    pos = [p for p in ps if p.kind <= 1]
    kwo = [p for p in ps if p.kind == 3]
    one = lambda k: next((p.name for p in ps if p.kind == k), None)
    return FullArgSpec([p.name for p in pos], one(2), one(4), tuple(p.default for p in pos if p.default is not _empty) or None, [p.name for p in kwo],
                       {p.name: p.default for p in kwo if p.default is not _empty} or None, getattr(f, "__annotations__", {}))


def getmembers(o, predicate=None):
    out = []
    for n in dir(o):
        try:
            v = getattr(o, n)
        except AttributeError:
            continue
        if predicate is None or predicate(v):
            out.append((n, v))
    return sorted(out, key=lambda t: t[0])


def getmro(cls):
    return cls.__mro__


def cleandoc(doc):
    lines = doc.expandtabs().split("\n")
    margin = min((len(l) - len(l.lstrip()) for l in lines[1:] if l.strip()), default=0)
    lines = [lines[0].lstrip()] + [l[margin:] for l in lines[1:]]
    while lines and not lines[-1]:
        lines.pop()
    while lines and not lines[0]:
        lines.pop(0)
    return "\n".join(lines)


def getdoc(o):
    d = getattr(o, "__doc__", None)
    return cleandoc(d) if isinstance(d, str) else None


def getmodule(o):
    import sys
    return sys.modules.get(getattr(o, "__module__", None))


def getfile(o):
    m = o if ismodule(o) else getmodule(o)
    f = getattr(m, "__file__", None)
    if f is None:
        raise TypeError(f"{o!r} is a built-in")
    return f


getsourcefile = getfile


def _block(lines, start):
    """The lines of the definition (with its decorators) that starts at index `start`."""
    ind = lambda s: len(s) - len(s.lstrip())
    base, i, depth, seen = ind(lines[start]), start, 0, False
    while i < len(lines) and not lines[i].lstrip().startswith(("def ", "class ", "async def ")) and lines[i].lstrip().startswith("@"):
        i += 1
    if "lambda" in lines[start] and not lines[start].lstrip().startswith(("def ", "class ", "async ", "@")):
        return lines[start:start + 1]
    for j in range(i, len(lines)):
        code = lines[j].split("#")[0]
        if not seen:
            depth += sum(code.count(c) for c in "([{") - sum(code.count(c) for c in ")]}")
            if depth <= 0 and (":" in code):
                seen = True
                if code.rstrip()[-1:] != ":":
                    return lines[start:j + 1]
        elif code.strip() and ind(lines[j]) <= base:
            end = j
            break
    else:
        end = len(lines)
    while end > start and not lines[end - 1].strip():
        end -= 1
    return lines[start:end]


def getsourcelines(o):
    o = unwrap(o)
    try:
        with open(getfile(o)) as f:
            lines = f.readlines()
    except (OSError, TypeError):
        if not isfunction(o) and not ismethod(o) and not isclass(o) and not ismodule(o):
            raise TypeError(f"module, class, method, function, traceback, frame, or code object was expected, got {type(o).__name__}") from None
        raise OSError("could not get source code") from None
    if ismodule(o):
        return lines, 0
    if isclass(o):
        import re
        names, start, seek = o.__qualname__.split("."), 0, -1
        for n in names:
            pat = re.compile(rf"\s*class\s+{n}\b")
            start = next((i for i in range(seek + 1, len(lines)) if pat.match(lines[i])), None)
            if start is None:
                raise OSError("could not find class definition")
            seek = start
    else:
        start = getattr(o, "__func__", o).__code__.co_firstlineno - 1
    while start > 0 and lines[start - 1].lstrip().startswith("@"):
        start -= 1
    return _block(lines, start), start + 1


def getsource(o):
    return "".join(getsourcelines(o)[0])


def unwrap(f, *, stop=None):
    while hasattr(f, "__wrapped__") and not (stop and stop(f)):
        f = f.__wrapped__
    return f


def getattr_static(o, name, default=_empty):
    if hasattr(o, "__dict__") and name in o.__dict__:
        return o.__dict__[name]
    for c in (o if isinstance(o, type) else type(o)).__mro__:
        if name in c.__dict__:
            return c.__dict__[name]
    if default is _empty:
        raise AttributeError(name)
    return default


def get_annotations(o, *, globals=None, locals=None, eval_str=False):
    if isinstance(o, type) and "__annotate__" not in o.__dict__ and "__annotations__" not in o.__dict__:
        return {}
    return dict(getattr(o, "__annotations__", {}))


def currentframe():
    import sys
    return sys._getframe(1)


def stack(context=1):
    import linecache
    import sys
    out, f = [], sys._getframe(1)
    while f is not None:
        c = f.f_code
        out.append(FrameInfo(f, c.co_filename, f.f_lineno, c.co_name, [linecache.getline(c.co_filename, f.f_lineno)] if context else None, 0 if context else None))
        f = f.f_back
    return out
