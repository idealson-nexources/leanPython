"""Command-line parsing."""
import os as _os
import sys as _sys
import textwrap as _tw
import shutil as _sh

SUPPRESS, OPTIONAL, ZERO_OR_MORE, ONE_OR_MORE, REMAINDER, PARSER = "==SUPPRESS==", "?", "*", "+", "...", "A..."


class ArgumentError(Exception):
    def __init__(self, argument, message):
        self.argument_name = argument._name() if argument is not None else None
        self.message = message

    def __str__(self):
        return self.message if self.argument_name is None else f"argument {self.argument_name}: {self.message}"


class ArgumentTypeError(Exception): pass


class Namespace:
    def __init__(self, **kw):
        self.__dict__.update(kw)

    def __eq__(self, o):
        return isinstance(o, Namespace) and vars(self) == vars(o)

    def __contains__(self, k):
        return k in self.__dict__

    def __repr__(self):
        return f"Namespace({', '.join(f'{k}={v!r}' for k, v in self.__dict__.items())})"


class FileType:
    def __init__(self, mode="r", bufsize=-1, encoding=None, errors=None):
        self._mode, self._enc = mode, encoding

    def __call__(self, s):
        if s == "-":
            return _sys.stdin if "r" in self._mode else _sys.stdout
        try:
            return open(s, self._mode, encoding=self._enc)
        except OSError as e:
            raise ArgumentTypeError(f"can't open '{s}': {e}") from None


class HelpFormatter:
    raw_description = raw_text = defaults = False


class RawDescriptionHelpFormatter(HelpFormatter):
    raw_description = True


class RawTextHelpFormatter(RawDescriptionHelpFormatter):
    raw_text = True


class ArgumentDefaultsHelpFormatter(HelpFormatter):
    defaults = True


class MetavarTypeHelpFormatter(HelpFormatter): pass


class Action:
    def __init__(self, option_strings, dest, nargs=None, const=None, default=None, type=None, choices=None, required=False, help=None, metavar=None):
        self.option_strings, self.dest, self.nargs, self.const, self.default = option_strings, dest, nargs, const, default
        self.type, self.choices, self.required, self.help, self.metavar = type, choices, required, help, metavar

    def _name(self):
        if self.option_strings:
            return "/".join(self.option_strings)
        if self.metavar not in (None, SUPPRESS):
            return self.metavar
        if self.dest not in (None, SUPPRESS):
            return self.dest
        return "{" + ",".join(self.choices) + "}" if self.choices else None

    def format_usage(self):
        return self.option_strings[0]

    def __call__(self, parser, namespace, values, option_string=None):
        raise NotImplementedError(".__call__() not defined")


class _Store(Action):
    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, v)


class _Const(Action):
    def __init__(self, option_strings, dest, const=None, default=None, required=False, help=None, metavar=None):
        super().__init__(option_strings, dest, 0, const, default, required=required, help=help)

    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, self.const)


class _True(_Const):
    def __init__(self, option_strings, dest, default=False, required=False, help=None):
        super().__init__(option_strings, dest, True, default, required, help)


class _False(_Const):
    def __init__(self, option_strings, dest, default=True, required=False, help=None):
        super().__init__(option_strings, dest, False, default, required, help)


class _Append(Action):
    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, list(getattr(ns, self.dest, None) or []) + [v])


class _AppendConst(_Const):
    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, list(getattr(ns, self.dest, None) or []) + [self.const])


class _Extend(Action):
    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, list(getattr(ns, self.dest, None) or []) + list(v))


class _Count(_Const):
    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, (getattr(ns, self.dest, None) or 0) + 1)


class _Help(_Const):
    def __init__(self, option_strings, dest=SUPPRESS, default=SUPPRESS, help=None):
        super().__init__(option_strings, dest, None, default, help=help)

    def __call__(self, p, ns, v, opt=None):
        p.print_help()
        p.exit()


class _Version(_Const):
    def __init__(self, option_strings, version=None, dest=SUPPRESS, default=SUPPRESS, help="show program's version number and exit"):
        super().__init__(option_strings, dest, None, default, help=help)
        self.version = version

    def __call__(self, p, ns, v, opt=None):
        print((self.version or "").replace("%(prog)s", p.prog))
        p.exit()


class BooleanOptionalAction(Action):
    def __init__(self, option_strings, dest, default=None, type=None, choices=None, required=False, help=None, metavar=None):
        o = []
        for s in option_strings:
            o.append(s)
            if s.startswith("--"):
                o.append("--no-" + s[2:])
        super().__init__(o, dest, 0, None, default, required=required, help=help)

    def __call__(self, p, ns, v, opt=None):
        setattr(ns, self.dest, not opt.startswith("--no-"))

    def format_usage(self):
        return " | ".join(self.option_strings)


class _SubParsers(Action):
    def __init__(self, option_strings, dest=SUPPRESS, prog=None, parser_class=None, required=False, help=None, metavar=None):
        self._prog, self._cls, self._map, self._helps = prog, parser_class, {}, []
        super().__init__(option_strings, dest, PARSER, choices=self._map, required=required, help=help, metavar=metavar)

    def add_parser(self, name, *, help=None, aliases=(), **kw):
        kw.setdefault("prog", f"{self._prog} {name}")
        p = self._cls(**kw)
        for n in (name,) + tuple(aliases):
            self._map[n] = p
        if help is not None:
            a = Action([], name + (f" ({', '.join(aliases)})" if aliases else ""), help=help)
            self._helps.append(a)
        return p

    def __call__(self, p, ns, v, opt=None):
        name, rest = v[0], v[1:]
        if self.dest is not SUPPRESS:
            setattr(ns, self.dest, name)
        if name not in self._map:
            raise ArgumentError(self, f"unknown parser {name!r} (choices: {', '.join(self._map)})")
        sub, extra = self._map[name].parse_known_args(rest)
        for k, x in vars(sub).items():
            setattr(ns, k, x)
        if extra:
            ns.__dict__.setdefault("_unrecognized", []).extend(extra)


_ACTIONS = {None: _Store, "store": _Store, "store_const": _Const, "store_true": _True, "store_false": _False, "append": _Append, "append_const": _AppendConst,
            "count": _Count, "help": _Help, "version": _Version, "extend": _Extend, "parsers": _SubParsers}


class _Group:
    def __init__(self, parser, title=None, description=None):
        self._p, self.title, self.description, self._group_actions = parser, title, description, []

    def add_argument(self, *a, **k):
        return self._p._add(self, a, k)

    def add_argument_group(self, *a, **k):
        return self._p.add_argument_group(*a, **k)

    def add_mutually_exclusive_group(self, *, required=False):
        g = _Exclusive(self._p, self, required)
        self._p._exclusive.append(g)
        return g


class _Exclusive(_Group):
    def __init__(self, parser, parent, required):
        super().__init__(parser)
        self._parent, self.required, self._members = parent, required, []

    def add_argument(self, *a, **k):
        x = self._p._add(self._parent, a, k)
        self._members.append(x)
        return x


class ArgumentParser:
    def __init__(self, prog=None, usage=None, description=None, epilog=None, parents=(), formatter_class=HelpFormatter, prefix_chars="-",
                 fromfile_prefix_chars=None, argument_default=None, conflict_handler="error", add_help=True, allow_abbrev=True, exit_on_error=True):
        self.prog = prog or _os.path.basename(_sys.argv[0] if _sys.argv else "")
        self.usage, self.description, self.epilog, self.formatter_class = usage, description, epilog, formatter_class
        self.argument_default, self.allow_abbrev, self.exit_on_error = argument_default, allow_abbrev, exit_on_error
        self.prefix_chars, self.conflict_handler = prefix_chars, conflict_handler
        self._positionals, self._optionals = _Group(self, "positional arguments"), _Group(self, "options")
        self._groups, self._actions, self._opts, self._defaults, self._exclusive, self._subparsers = [], [], {}, {}, [], None
        if add_help:
            self.add_argument("-h", "--help", action="help", default=SUPPRESS, help="show this help message and exit")
        for p in parents:
            for g, h in [(p._positionals, self._positionals), (p._optionals, self._optionals)] + [(g, None) for g in p._groups]:
                h = h or self.add_argument_group(g.title, g.description)
                for a in g._group_actions:
                    self._register(h, a)
            self._defaults.update(p._defaults)

    # -- definition --------------------------------------------------------
    def add_argument(self, *a, **k):
        return self._add(None, a, k)

    def _add(self, group, names, kw):
        action = kw.pop("action", None)
        cls = _ACTIONS.get(action, action) if not isinstance(action, type) else action
        if isinstance(cls, str):
            raise ValueError(f"unknown action {action!r}")
        if not names or len(names) == 1 and names[0][0] not in self.prefix_chars:
            dest = kw.pop("dest", None) or (names[0] if names else None)
            opts = []
            n = kw.get("nargs")
            if n not in (OPTIONAL, ZERO_OR_MORE, REMAINDER, SUPPRESS, 0) or n == ZERO_OR_MORE and "default" not in kw:
                kw["required"] = True
        else:
            opts = list(names)
            for o in opts:
                if o[0] not in self.prefix_chars:
                    raise ValueError(f"invalid option string {o!r}: must start with a character {self.prefix_chars!r}")
            dest = kw.pop("dest", None) or next((o for o in opts if len(o) > 1 and o[1] in self.prefix_chars), opts[0]).lstrip(self.prefix_chars).replace("-", "_")
        if "default" not in kw:
            if dest in self._defaults:
                kw["default"] = self._defaults[dest]
            elif self.argument_default is not None:
                kw["default"] = self.argument_default
        a = cls(opts, dest, **kw)
        if a.type is not None and not callable(a.type):
            raise ValueError(f"{a.type!r} is not callable")
        return self._register(group or (self._optionals if opts else self._positionals), a)

    def _register(self, group, a):
        for o in a.option_strings:
            if o in self._opts and self.conflict_handler != "resolve":
                raise ArgumentError(a, f"conflicting option string: {o}")
            self._opts[o] = a
        self._actions.append(a)
        group._group_actions.append(a)
        return a

    def add_argument_group(self, title=None, description=None, **kw):
        g = _Group(self, title, description)
        self._groups.append(g)
        return g

    def add_mutually_exclusive_group(self, *, required=False):
        return self._optionals.add_mutually_exclusive_group(required=required)

    def add_subparsers(self, *, title=None, description=None, prog=None, parser_class=None, **kw):
        group = self.add_argument_group(title or "subcommands", description) if title or description else self._positionals
        pos = [_usage_part(a) for a in self._positionals._group_actions]
        kw.pop("action", None)
        a = _SubParsers([], prog=prog or " ".join([self.prog] + pos), parser_class=parser_class or type(self), **kw)
        self._subparsers = a
        return self._register(group, a)

    def set_defaults(self, **kw):
        self._defaults.update(kw)
        for a in self._actions:
            if a.dest in kw:
                a.default = kw[a.dest]

    def get_default(self, dest):
        for a in self._actions:
            if a.dest == dest and a.default is not None:
                return a.default
        return self._defaults.get(dest)

    # -- parsing -----------------------------------------------------------
    def parse_args(self, args=None, namespace=None):
        ns, extra = self.parse_known_args(args, namespace)
        if extra:
            self.error(f"unrecognized arguments: {' '.join(extra)}")
        return ns

    def parse_known_args(self, args=None, namespace=None):
        args = list(_sys.argv[1:] if args is None else args)
        ns = Namespace() if namespace is None else namespace
        for a in self._actions:
            if a.dest is not SUPPRESS and a.default is not SUPPRESS and not hasattr(ns, a.dest):
                setattr(ns, a.dest, a.default)
        for k, v in self._defaults.items():
            if not hasattr(ns, k):
                setattr(ns, k, v)
        try:
            extra = self._parse(args, ns)
        except ArgumentError as e:
            if not self.exit_on_error:
                raise
            self.error(str(e))
        extra += ns.__dict__.pop("_unrecognized", [])
        return ns, extra
    parse_intermixed_args = parse_args

    def _option(self, s):
        """(action, option string, explicit argument) for an option-looking string, None for a positional."""
        if not s or s[0] not in self.prefix_chars:
            return None
        if s in self._opts:
            return self._opts[s], s, None
        if len(s) == 1:
            return None
        o, eq, v = s.partition("=")
        if eq and o in self._opts:
            return self._opts[o], o, v
        if s[1] in self.prefix_chars:
            if self.allow_abbrev:
                m = [x for x in self._opts if x.startswith(o)]
                if len(m) > 1:
                    raise ArgumentError(None, f"ambiguous option: {s} could match {', '.join(m)}")
                if m:
                    return self._opts[m[0]], m[0], v if eq else None
        elif s[:2] in self._opts:
            return self._opts[s[:2]], s[:2], s[2:]
        try:
            float(s)
            if not any(_isnum(x) for x in self._opts):
                return None
        except ValueError:
            pass
        return None if " " in s else (None, s, None)

    def _parse(self, args, ns):
        kinds = []
        rest = False
        for s in args:
            if rest:
                kinds.append("A")
            elif s == "--":
                kinds.append("-")
                rest = True
            else:
                kinds.append("A" if self._option(s) is None else "O")
        pos = [a for a in self._actions if not a.option_strings]
        seen, extra = [], []
        i, n = 0, len(args)

        def run(a, vals, opt=None):
            seen.append(a)
            for g in self._exclusive:
                if a in g._members:
                    for b in g._members:
                        if b is not a and b in seen and (b.option_strings or getattr(ns, b.dest, None) is not b.default):
                            raise ArgumentError(a, f"not allowed with argument {b._name()}")
            v = self._values(a, vals)
            if v is not SUPPRESS:
                a(self, ns, v, opt)

        def avail(i):
            j = i
            while j < n and kinds[j] in "A-":
                j += 1
            return j

        def positionals(i):
            nonlocal pos
            while pos:
                j = avail(i)
                idx = [k for k in range(i, j) if kinds[k] == "A"]
                need = [_minmax(a.nargs) for a in pos]
                # greedy matching, leaving the minimum for the later positionals
                if pos[0].nargs in (PARSER, REMAINDER):
                    if pos[0].nargs == PARSER and not idx:
                        return i
                    a = pos.pop(0)
                    run(a, [args[k] for k in range(idx[0] if idx else i, n) if not (kinds[k] == "-" and k < (idx[0] if idx else 0))])
                    return n
                lo, hi = need[0]
                after = 0
                if len(idx) < lo:
                    return i
                for l, _ in need[1:]:
                    if len(idx) >= lo + after + l:
                        after += l
                    else:
                        break
                take = min(hi, max(lo, len(idx) - after))
                if take == 0 and j < n and lo == 0 and not idx:
                    return i
                a = pos.pop(0)
                run(a, [args[k] for k in idx[:take]])
                i = idx[take - 1] + 1 if take else i
            return i
        while i < n:
            if kinds[i] in "A-":
                k = positionals(i)
                if k == i:
                    j = avail(i)
                    extra += [args[q] for q in range(i, j) if kinds[q] == "A" or len(extra)]
                    i = j
                else:
                    i = k
                continue
            a, opt, val = self._option(args[i])
            s = args[i]
            i += 1
            if a is None:
                extra.append(s)
                continue
            while True:
                lo, hi = _minmax(a.nargs)
                if val is not None and hi == 0:
                    # `-vq` is `-v -q`
                    if opt[1:2] not in self.prefix_chars and "-" + val[:1] in self._opts and val and "=" not in s[:3]:
                        run(a, [], opt)
                        opt = "-" + val[0]
                        a, val = self._opts[opt], val[1:] or None
                        continue
                    raise ArgumentError(a, f"ignored explicit argument {val!r}")
                if val is not None:
                    if lo > 1:
                        raise ArgumentError(a, _expected(a.nargs))
                    run(a, [val], opt)
                    break
                j = i
                while j < n and j - i < hi and (kinds[j] == "A" or a.nargs == REMAINDER):
                    j += 1
                if j - i < lo:
                    raise ArgumentError(a, _expected(a.nargs))
                run(a, args[i:j], opt)
                i = j
                break
        positionals(n)
        missing = [a._name() for a in self._actions if a.required and a not in seen]
        if missing:
            raise ArgumentError(None, f"the following arguments are required: {', '.join(missing)}")
        for a in self._actions:
            if a not in seen and isinstance(a.default, str) and a.dest is not SUPPRESS and getattr(ns, a.dest, None) is a.default and a.default is not SUPPRESS:
                setattr(ns, a.dest, self._one(a, a.default))
        for g in self._exclusive:
            if g.required and not any(a in seen for a in g._members):
                raise ArgumentError(None, f"one of the arguments {' '.join(a._name() for a in g._members if a.help is not SUPPRESS)} is required")
        return extra

    def _values(self, a, vals):
        n = a.nargs
        if n == OPTIONAL and not vals:
            v = a.const if a.option_strings else a.default
            return self._one(a, v) if isinstance(v, str) else v
        if n == ZERO_OR_MORE and not vals and not a.option_strings:
            return a.default if a.default is not None else []
        if n in (None, OPTIONAL):
            v = self._one(a, vals[0])
            self._choice(a, v)
            return v
        if n == PARSER:
            self._choice(a, vals[0])
            return vals
        r = [self._one(a, v) for v in vals]
        if n != REMAINDER:
            for v in r:
                self._choice(a, v)
        return r

    def _one(self, a, s):
        f = a.type
        if f is None:
            return s
        try:
            return f(s)
        except ArgumentTypeError as e:
            raise ArgumentError(a, str(e)) from None
        except (TypeError, ValueError):
            raise ArgumentError(a, f"invalid {getattr(f, '__name__', repr(f))} value: {s!r}") from None

    def _choice(self, a, v):
        if a.choices is not None and v not in a.choices:
            raise ArgumentError(a, f"invalid choice: {v!r} (choose from {', '.join(map(repr, a.choices))})")

    # -- help --------------------------------------------------------------
    def format_usage(self):
        if self.usage is not None:
            return f"usage: {self.usage.replace('%(prog)s', self.prog)}\n"
        parts = []
        done = set()
        for a in [a for a in self._actions if a.option_strings] + [a for a in self._actions if not a.option_strings]:
            if a.help is SUPPRESS or id(a) in done:
                continue
            g = next((g for g in self._exclusive if a in g._members), None)
            if g:
                ms = [m for m in g._members if m.help is not SUPPRESS]
                done |= {id(m) for m in ms}
                parts.append(("(%s)" if g.required else "[%s]") % " | ".join(_usage_part(m).strip("[]") if m.option_strings else _usage_part(m) for m in ms))
            else:
                parts.append(_usage_part(a))
        head = f"usage: {self.prog}"
        w = _width()
        if len(" ".join([head] + parts)) <= w:
            return " ".join([head] + parts) + "\n"
        k = len(head) + 1 if len(head) <= 0.75 * w else 7
        nopt = sum(p.startswith(("[-", "(-", "-")) for p in parts)
        lines = []
        for chunk in ([parts[:nopt], parts[nopt:]] if len(head) <= 0.75 * w else [parts[:nopt], parts[nopt:]]):
            cur = []
            n = k - 1
            for p in chunk:
                if n + 1 + len(p) > w and cur:
                    lines.append(" " * k + " ".join(cur))
                    cur, n = [], k - 1
                cur.append(p)
                n += 1 + len(p)
            if cur:
                lines.append(" " * k + " ".join(cur))
        if len(head) <= 0.75 * w:
            lines[0] = head + " " + lines[0].lstrip()
        else:
            lines.insert(0, head)
        return "\n".join(lines) + "\n"

    def _expand(self, a):
        h = a.help or ""
        if self.formatter_class.defaults and "%(default)" not in h and a.default not in (SUPPRESS, None) and (a.option_strings or a.nargs in ("?", "*")):
            h += " (default: %(default)s)"
        if "%" not in h:
            return h
        d = {**vars(a), "prog": self.prog}
        d = {k: getattr(v, "__name__", v) for k, v in d.items() if v is not SUPPRESS}
        if a.choices is not None:
            d["choices"] = ", ".join(map(str, a.choices))
        return h % d

    def format_help(self):
        w = _width()
        raw = self.formatter_class
        out = [self.format_usage()]

        def para(t, ind=0):
            t = t.replace("%(prog)s", self.prog)
            if raw.raw_description:
                return _tw.indent(t, " " * ind) + "\n"
            return _tw.fill(" ".join(t.split()), max(w - ind, 11) + ind, initial_indent=" " * ind, subsequent_indent=" " * ind) + "\n"
        if self.description:
            out.append(para(self.description))
        rows = []
        groups = [self._positionals, self._optionals] + self._groups
        for g in groups:
            sec = []
            for a in g._group_actions:
                if a.help is SUPPRESS:
                    continue
                sec.append((2, _heading(a), self._expand(a)))
                if isinstance(a, _SubParsers):
                    sec += [(4, _heading(h), self._expand(h)) for h in a._helps]
            rows.append((g, sec))
        width = min(max([i + len(h) for _, s in rows for i, h, _ in s] + [0]) + 2, min(24, max(w - 20, 4)))
        for g, sec in rows:
            if not sec and not g.description:
                continue
            t = (g.title + ":\n") if g.title else ""
            if g.description:
                t += para(g.description, 2) + ("\n" if sec else "")
            for i, h, d in sec:
                left = " " * i + h
                if not d.strip():
                    t += left + "\n"
                    continue
                lines = d.splitlines() if raw.raw_text else _tw.wrap(" ".join(d.split()), max(w - width, 11))
                if len(left) <= width - 2:
                    t += left.ljust(width) + lines[0] + "\n"
                    lines = lines[1:]
                else:
                    t += left + "\n"
                t += "".join(" " * width + l + "\n" for l in lines)
            out.append(t)
        if self.epilog:
            out.append(para(self.epilog))
        return "\n".join(out)

    def print_help(self, file=None):
        (file or _sys.stdout).write(self.format_help())

    def print_usage(self, file=None):
        (file or _sys.stdout).write(self.format_usage())

    def exit(self, status=0, message=None):
        if message:
            _sys.stderr.write(message)
        _sys.exit(status)

    def error(self, message):
        self.print_usage(_sys.stderr)
        self.exit(2, f"{self.prog}: error: {message}\n")


def _isnum(s):
    try:
        float(s)
        return True
    except ValueError:
        return False


def _width():
    return _sh.get_terminal_size().columns - 2


def _minmax(n):
    big = 1 << 60
    return {None: (1, 1), OPTIONAL: (0, 1), ZERO_OR_MORE: (0, big), ONE_OR_MORE: (1, big), REMAINDER: (0, big), PARSER: (1, big)}.get(n) or (n, n) if n != 0 else (0, 0)


def _expected(n):
    return {None: "expected one argument", OPTIONAL: "expected at most one argument", ONE_OR_MORE: "expected at least one argument"}.get(
        n, f"expected {n} argument{'' if n == 1 else 's'}")


def _meta(a, default):
    m = a.metavar if a.metavar is not None else "{" + ",".join(map(str, a.choices)) + "}" if a.choices is not None else default
    get = (lambda i: m[i]) if isinstance(m, tuple) else lambda i: m
    n = a.nargs
    if n is None:
        return get(0)
    if n == OPTIONAL:
        return f"[{get(0)}]"
    if n == ZERO_OR_MORE:
        return f"[{get(0)} ...]"
    if n == ONE_OR_MORE:
        return f"{get(0)} [{get(1 if isinstance(m, tuple) else 0)} ...]"
    if n == REMAINDER:
        return "..."
    if n == PARSER:
        return f"{get(0)} ..."
    return " ".join(get(i) for i in range(n))


def _usage_part(a):
    if not a.option_strings:
        return _meta(a, a.dest)
    s = a.format_usage() if a.nargs == 0 else f"{a.option_strings[0]} {_meta(a, a.dest.upper())}"
    return s if a.required else f"[{s}]"


def _heading(a):
    if not a.option_strings:
        if isinstance(a, _SubParsers) or a.metavar is not None or a.choices is not None:
            m = a.metavar if a.metavar is not None else "{" + ",".join(map(str, a.choices)) + "}"
            return m if isinstance(m, str) else " ".join(m)
        return a.dest
    if a.nargs == 0:
        return ", ".join(a.option_strings)
    m = _meta(a, a.dest.upper())
    return ", ".join(f"{o} {m}" for o in a.option_strings)
