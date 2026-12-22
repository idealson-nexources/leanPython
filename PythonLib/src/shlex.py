import re

_unsafe = re.compile(r"[^\w@%+=:,./-]", re.ASCII)


def quote(s):
    if not s:
        return "''"
    return s if _unsafe.search(s) is None else "'" + s.replace("'", "'\"'\"'") + "'"


def join(args):
    return " ".join(map(quote, args))


def split(s, comments=False, posix=True):
    if s is None:
        raise ValueError("s argument must not be None")
    out, cur, q, i, n = [], None, "", 0, len(s)
    while i < n:
        c = s[i]
        i += 1
        if q:
            if c == q:
                q = ""
                if not posix:
                    cur += c
            elif c == "\\" and q == '"' and posix:
                if i == n:
                    raise ValueError("No escaped character")
                if s[i] in '"\\':
                    c = s[i]
                    i += 1
                    cur += c
                else:
                    cur += c
            else:
                cur += c
        elif c in " \t\r\n":
            if cur is not None:
                out.append(cur)
                cur = None
        elif comments and c == "#":
            while i < n and s[i] != "\n":
                i += 1
        elif c in "'\"":
            q = c
            cur = (cur or "") + ("" if posix else c)
        elif c == "\\" and posix:
            if i == n:
                raise ValueError("No escaped character")
            cur = (cur or "") + s[i]
            i += 1
        else:
            cur = (cur or "") + c
    if q:
        raise ValueError("No closing quotation")
    if cur is not None:
        out.append(cur)
    return out
