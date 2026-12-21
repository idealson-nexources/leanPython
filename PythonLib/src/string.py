"""String constants and templates."""
import re as _re

whitespace = " \t\n\r\v\f"
ascii_lowercase = "abcdefghijklmnopqrstuvwxyz"
ascii_uppercase = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
ascii_letters = ascii_lowercase + ascii_uppercase
digits = "0123456789"
hexdigits = digits + "abcdef" + "ABCDEF"
octdigits = "01234567"
punctuation = r"""!"#$%&'()*+,-./:;<=>?@[\]^_`{|}~"""
printable = digits + ascii_letters + punctuation + whitespace


def capwords(s, sep=None):
    return (sep or " ").join(x.capitalize() for x in s.split(sep))


class Template:
    delimiter = "$"
    _pat = _re.compile(r"\$(?:(?P<escaped>\$)|(?P<named>[_a-zA-Z][_a-zA-Z0-9]*)|\{(?P<braced>[_a-zA-Z][_a-zA-Z0-9]*)\}|(?P<invalid>))")

    def __init__(self, template):
        self.template = template

    def _sub(self, m, safe):
        def conv(mo):
            name = mo.group("named") or mo.group("braced")
            if name is not None:
                if safe and name not in m:
                    return mo.group()
                return str(m[name])
            if mo.group("escaped") is not None:
                return "$"
            if safe:
                return mo.group()
            i = mo.start()
            lines = self.template[:i].splitlines(keepends=True)
            raise ValueError(f"Invalid placeholder in string: line {len(lines) or 1}, col {i - len(''.join(lines[:-1])) + 1 if lines else 1}")
        return self._pat.sub(conv, self.template)

    def substitute(self, mapping={}, /, **kw):
        return self._sub({**mapping, **kw}, False)

    def safe_substitute(self, mapping={}, /, **kw):
        return self._sub({**mapping, **kw}, True)


class Formatter:
    def format(self, fmt, /, *args, **kw):
        return self.vformat(fmt, args, kw)

    def vformat(self, fmt, args, kw):
        return fmt.format(*args, **kw)
