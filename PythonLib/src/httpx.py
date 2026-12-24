"""Types of httpx; requests reach `aiohttp` servers of this process, anything else fails with ConnectError.
Redirects are not followed, and options that would change the request raise NotImplementedError."""
import _loopback
from urllib.parse import parse_qsl, unquote, urlencode, urlsplit


def _refuse(what):
    raise NotImplementedError(f"httpx (the replacement of LeanPython): {what}")


class HTTPError(Exception): pass


class RequestError(HTTPError):
    def __init__(self, message, *, request=None):
        super().__init__(message)
        self.request = request


class TransportError(RequestError): pass
class TimeoutException(TransportError): pass
class NetworkError(TransportError): pass
class ConnectError(NetworkError): pass
class ReadTimeout(TimeoutException): pass
class UnsupportedProtocol(TransportError): pass


class HTTPStatusError(HTTPError):
    def __init__(self, message, *, request, response):
        super().__init__(message)
        self.request, self.response = request, response


class Headers(dict):
    """Case-insensitive mapping."""

    def __init__(self, d=()):
        super().__init__({k.lower(): v for k, v in dict(d).items()})

    def __getitem__(self, k): return super().__getitem__(k.lower())
    def __contains__(self, k): return super().__contains__(k.lower())
    def get(self, k, d=None): return super().get(k.lower(), d)


class Request:
    def __init__(self, method, url, headers=None, content=None):
        self.method, self.url, self.headers, self.content = method.upper(), url, dict(headers or {}), content or b""


class Response:
    def __init__(self, status_code, *, headers=None, content=b"", text=None, json=None, request=None):
        import json as j
        self.status_code, self.headers, self._request = status_code, Headers(headers or {}), request
        self.content, kind = content, None
        if json is not None:
            self.content, kind = j.dumps(json, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode(), "application/json"
        elif text is not None:
            self.content, kind = text.encode(), "text/plain; charset=utf-8"
        if kind or content:
            self.headers.setdefault("content-length", str(len(self.content)))
        if kind:
            self.headers.setdefault("content-type", kind)

    @property
    def request(self):
        if self._request is None:
            raise RuntimeError("The request instance has not been set on this response.")
        return self._request

    def __repr__(self): return f"<Response [{self.status_code}{(' ' + self.reason_phrase).rstrip()}]>"

    @property
    def reason_phrase(self):
        from http import HTTPStatus
        try:
            return HTTPStatus(self.status_code).phrase
        except ValueError:
            return ""

    @property
    def text(self):
        c = self.headers.get("content-type", "").partition("charset=")[2].strip(' "').lower()
        return self.content.decode(c if c in ("latin-1", "iso-8859-1", "ascii", "utf-16") else "utf-8", "replace")
    @property
    def is_success(self): return 200 <= self.status_code < 300

    def json(self):
        import json
        return json.loads(self.content)

    def raise_for_status(self):
        if self._request is None:
            raise RuntimeError("Cannot call `raise_for_status` as the request instance has not been set on this response.")
        if self.is_success:
            return self
        n = self.status_code
        kind = {1: "Informational response", 3: "Redirect response", 4: "Client error", 5: "Server error"}.get(n // 100, "Invalid status code")
        where = f"\nRedirect location: '{self.headers['location']}'" if "location" in self.headers and n // 100 == 3 else ""
        raise HTTPStatusError(f"{kind} '{n} {self.reason_phrase}' for url '{self.request.url}'{where}\nFor more information check: "
                              f"https://developer.mozilla.org/en-US/docs/Web/HTTP/Status/{n}", request=self.request, response=self)


async def _send(method, url, *, params=None, headers=None, content=None, json=None, data=None, timeout=None, follow_redirects=False, verify=True, **kw):
    if kw:
        _refuse(", ".join(kw))
    headers, kind = Headers(headers or {}), None
    if json is not None:
        import json as j
        content, kind = j.dumps(json, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode(), "application/json"
    elif data is not None:
        if not isinstance(data, dict):
            _refuse("data that is not a dictionary")
        content, kind = urlencode(data, doseq=True).encode(), "application/x-www-form-urlencoded"
    if kind:
        headers.setdefault("content-type", kind)
    if isinstance(content, str):
        content = content.encode()
    req = Request(method, url, headers, content)
    u = urlsplit(str(url))
    if u.scheme not in ("http", "https"):
        raise UnsupportedProtocol("Request URL is missing an 'http://' or 'https://' protocol.", request=req)
    serve = _loopback.servers.get(u.port or 80) if u.scheme == "http" and u.hostname in ("127.0.0.1", "localhost", "::1") else None
    if serve is None:
        raise ConnectError("All connection attempts failed", request=req)
    text = lambda v: "" if v is None else str(v).lower() if isinstance(v, bool) else str(v)
    query = parse_qsl(u.query, True) if params is None else []
    for k, v in params.items() if isinstance(params, dict) else params or ():
        query += [(k, text(x)) for x in (v if isinstance(v, (list, tuple)) else [v])]
    if len(dict(query)) != len(query):
        _refuse("a parameter that is there twice")
    status, h, body = await serve(req.method, unquote(u.path) or "/", dict(query), req.headers, req.content)
    if follow_redirects and "location" in h:
        _refuse("follow_redirects")
    return Response(status, headers=h, content=body, request=req)


def _send_now(method, url, **kw):
    """Drive a request to completion without an event loop."""
    c = _send(method, url, **kw)
    try:
        c.send(None)
    except StopIteration as e:
        return e.value
    c.close()
    raise ReadTimeout("the server needs the event loop that this blocking request stops", request=Request(method, url))


class _Base:
    def __init__(self, *, base_url="", headers=None, timeout=None, follow_redirects=False, verify=True, **kw):
        if kw:
            _refuse(", ".join(kw))
        self._base, self.headers, self._follow = str(base_url).rstrip("/"), Headers(headers or {}), follow_redirects

    def _args(self, url, kw):
        kw = {"follow_redirects": self._follow, **kw, "headers": {**self.headers, **Headers(kw.get("headers") or {})}}
        return url if "://" in url or not self._base else f"{self._base}/{url.removeprefix('/')}", kw


class Client(_Base):
    def __enter__(self): return self
    def __exit__(self, *a): pass
    def close(self): pass

    def request(self, method, url, **kw):
        url, kw = self._args(url, kw)
        return _send_now(method, url, **kw)

    def get(self, url, **kw): return self.request("GET", url, **kw)
    def post(self, url, **kw): return self.request("POST", url, **kw)


class AsyncClient(_Base):
    async def __aenter__(self): return self
    async def __aexit__(self, *a): pass
    async def aclose(self): pass

    async def request(self, method, url, **kw):
        url, kw = self._args(url, kw)
        return await _send(method, url, **kw)

    async def get(self, url, **kw): return await self.request("GET", url, **kw)
    async def post(self, url, **kw): return await self.request("POST", url, **kw)


class Timeout:
    def __init__(self, *a, **k): pass


def get(url, **kw): return _send_now("GET", url, **kw)
def post(url, **kw): return _send_now("POST", url, **kw)
