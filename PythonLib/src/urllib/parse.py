"""URL parsing."""
from collections import namedtuple as _nt

_SAFE = frozenset(b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-~")
_NETLOC = {"", "ftp", "http", "https", "file", "ws", "wss", "svn", "git", "ssh", "sftp", "git+ssh", "svn+ssh", "rsync", "nfs", "telnet", "mms", "shttp", "wais", "gopher", "nntp", "imap", "prospero", "rtsp", "rtspu"}


def quote_from_bytes(b, safe="/"):
    s = _SAFE | set(safe.encode("ascii", "ignore") if isinstance(safe, str) else safe)
    return "".join(chr(c) if c in s else f"%{c:02X}" for c in bytes(b))


def quote(s, safe="/", encoding="utf-8", errors="strict"):
    return quote_from_bytes(s.encode(encoding, errors) if isinstance(s, str) else s, safe)


def quote_plus(s, safe="", encoding="utf-8", errors="strict"):
    return quote(s, (safe if isinstance(safe, str) else safe.decode()) + " ", encoding, errors).replace(" ", "+")


def unquote_to_bytes(s):
    b = s.encode() if isinstance(s, str) else bytes(s)
    p = b.split(b"%")
    out = [p[0]]
    for x in p[1:]:
        try:
            out.append(bytes([int(x[:2], 16)]) + x[2:] if len(x) > 1 else b"%" + x)
        except ValueError:
            out.append(b"%" + x)
    return b"".join(out)


def unquote(s, encoding="utf-8", errors="replace"):
    return s if isinstance(s, str) and "%" not in s else unquote_to_bytes(s).decode(encoding, errors)


def unquote_plus(s, encoding="utf-8", errors="replace"):
    return unquote(s.replace("+", " "), encoding, errors)


def urlencode(query, doseq=False, safe="", encoding=None, errors=None, quote_via=quote_plus):
    out = []
    for k, v in query.items() if hasattr(query, "items") else query:
        vs = v if doseq and not isinstance(v, (str, bytes)) and hasattr(v, "__iter__") else [v]
        for x in vs:
            f = lambda y: quote_via(y if isinstance(y, (str, bytes)) else str(y), safe)
            out.append(f"{f(k)}={f(x)}")
    return "&".join(out)


def parse_qsl(qs, keep_blank_values=False, strict_parsing=False, separator="&", **kw):
    out = []
    for p in qs.split(separator):
        k, eq, v = p.partition("=")
        if not eq and strict_parsing:
            raise ValueError(f"bad query field: {p!r}")
        if v or keep_blank_values and p:
            out.append((unquote_plus(k), unquote_plus(v)))
    return out


def parse_qs(qs, *a, **k):
    out = {}
    for q, v in parse_qsl(qs, *a, **k):
        out.setdefault(q, []).append(v)
    return out


class _Net:
    @property
    def _hp(self):
        h = self.netloc.rpartition("@")[2]
        if h.startswith("["):
            a, _, p = h[1:].partition("]")
            return a, p[1:] or None
        a, _, p = h.partition(":")
        return a, p or None

    @property
    def username(self):
        u, at, _ = self.netloc.rpartition("@")
        return u.partition(":")[0] if at else None

    @property
    def password(self):
        u, at, _ = self.netloc.rpartition("@")
        u, c, p = u.partition(":")
        return p if at and c else None

    @property
    def hostname(self):
        return self._hp[0].lower() or None

    @property
    def port(self):
        p = self._hp[1]
        if p is None:
            return None
        if not (p.isdigit() and p.isascii()):
            raise ValueError(f"Port could not be cast to integer value as {p!r}")
        if int(p) > 65535:
            raise ValueError("Port out of range 0-65535")
        return int(p)


class SplitResult(_Net, _nt("SplitResult", "scheme netloc path query fragment")):
    def geturl(self): return urlunsplit(self)


class ParseResult(_Net, _nt("ParseResult", "scheme netloc path params query fragment")):
    def geturl(self): return urlunparse(self)


def urlsplit(url, scheme="", allow_fragments=True):
    url = url.lstrip("".join(map(chr, range(33))))
    for c in "\t\r\n":
        url = url.replace(c, "")
    net = q = frag = ""
    i = url.find(":")
    if i > 0 and url[0].isascii() and url[0].isalpha() and all(c.isascii() and c.isalnum() or c in "+-." for c in url[:i]):
        scheme, url = url[:i].lower(), url[i + 1:]
    if url[:2] == "//":
        e = min([k for k in (url.find(c, 2) for c in "/?#") if k >= 0] + [len(url)])
        net, url = url[2:e], url[e:]
        if ("[" in net) != ("]" in net):
            raise ValueError("Invalid IPv6 URL")
    if allow_fragments:
        url, _, frag = url.partition("#")
    url, _, q = url.partition("?")
    return SplitResult(scheme, net, url, q, frag)


def urlparse(url, scheme="", allow_fragments=True):
    s, n, p, q, f = urlsplit(url, scheme, allow_fragments)
    par = ""
    if ";" in p:
        i = p.find(";", p.rfind("/") + 1)
        if i >= 0:
            p, par = p[:i], p[i + 1:]
    return ParseResult(s, n, p, par, q, f)


def urlunsplit(c):
    s, n, u, q, f = c
    if n or s and s in _NETLOC and u[:2] != "//" and s == "file":
        u = "//" + n + ("/" if u and u[0] != "/" else "") + u
    return (s + ":" if s else "") + u + ("?" + q if q else "") + ("#" + f if f else "")


def urlunparse(c):
    s, n, u, p, q, f = c
    return urlunsplit((s, n, f"{u};{p}" if p else u, q, f))


def urldefrag(url):
    s, n, p, a, q, f = urlparse(url)
    return _nt("DefragResult", "url fragment")(urlunparse((s, n, p, a, q, "")) if "#" in url else url, f)


def urljoin(base, url, allow_fragments=True):
    if not base:
        return url
    if not url:
        return base
    bs, bn, bp, bpar, bq, bf = urlparse(base, "", allow_fragments)
    s, n, p, par, q, f = urlparse(url, bs, allow_fragments)
    if s != bs or s and s not in _NETLOC:
        return url
    if n:
        return urlunparse((s, n, p, par, q, f))
    if not p and not par:
        return urlunparse((s, bn, bp, bpar, q or bq, f))
    b = bp.split("/")
    if b[-1] != "":
        del b[-1]
    seg = p.split("/") if p[:1] == "/" else b + p.split("/")
    if p[:1] != "/":
        seg[1:-1] = filter(None, seg[1:-1])
    out = []
    for x in seg:
        if x == "..":
            if out:
                out.pop()
        elif x != ".":
            out.append(x)
    if seg[-1] in (".", ".."):
        out.append("")
    return urlunparse((s, bn, "/".join(out) or "/", par, q, f))
