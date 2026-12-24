"""Requests, responses and routing tables. What is not there raises NotImplementedError."""
import http as _http
import json as _json
import logging
import _loopback
from _unsupported import unavailable


def _refuse(what):
    raise NotImplementedError(f"aiohttp.web (the replacement of LeanPython): {what}")


def __getattr__(name):
    if name.startswith("__"):
        raise AttributeError(name)
    _refuse(name)


class _Headers(dict):
    """Case-insensitive, with one value for a name."""

    def __init__(self, d=()):
        super().__init__()
        for k, v in dict(d).items():
            self[k] = v

    def _key(self, k): return next((x for x in self if x.lower() == k.lower()), k)
    def __getitem__(self, k): return super().__getitem__(self._key(k))
    def __setitem__(self, k, v): super().__setitem__(self._key(k), v)
    def __contains__(self, k): return super().__contains__(self._key(k))
    def get(self, k, d=None): return super().get(self._key(k), d)


class Request:
    def __init__(self, method="GET", path="/", app=None, headers=None, match_info=None, query=None, body=b""):
        self.method, self.path, self.app, self.headers = method, path, app, _Headers(headers or {})
        self.match_info, self.query, self._body = match_info or {}, query or {}, body

    async def read(self): return self._body
    async def text(self): return self._body.decode()
    async def json(self): return _json.loads(self._body)


class Response:
    def __init__(self, *, body=None, status=200, reason=None, text=None, headers=None, content_type=None, charset=None):
        if body is not None and text is not None:
            raise ValueError("body and text are not allowed together")
        self.status, self.headers = status, _Headers(headers or {})
        try:
            self.reason = _http.HTTPStatus(status).phrase if reason is None else reason
        except ValueError:
            self.reason = ""
        if "content-type" in self.headers:
            if content_type or charset:
                raise ValueError("passing both Content-Type header and content_type or charset params is forbidden")
            if text is not None:
                if "charset" in self.headers["content-type"]:
                    _refuse("a charset in a header with text")
                self.headers["Content-Type"] += "; charset=utf-8"
        elif text is not None:
            self.headers["Content-Type"] = f"{content_type or 'text/plain'}; charset={charset or 'utf-8'}"
        elif content_type:
            self.headers["Content-Type"] = content_type + (f"; charset={charset}" if charset else "")
        if isinstance(body, str):
            body = body.encode()
            if "content-type" not in self.headers:
                self.headers["Content-Type"] = "text/plain; charset=utf-8"
        if not isinstance(body, (bytes, bytearray, memoryview, type(None))):
            _refuse(f"a body of type {type(body).__name__}")
        self.body = text.encode(charset or "utf-8") if text is not None else body

    @property
    def content_type(self): return self.headers.get("content-type", "application/octet-stream").partition(";")[0].strip().lower()
    @property
    def charset(self): return self.headers.get("content-type", "").partition("charset=")[2] or None
    @property
    def text(self): return None if self.body is None else self.body.decode(self.charset or "utf-8")


def json_response(data=None, *, text=None, body=None, status=200, reason=None, headers=None, content_type="application/json", dumps=_json.dumps):
    if text is not None or body is not None:
        _refuse("json_response with a text or a body")
    return Response(text=dumps(data), status=status, reason=reason, headers=headers, content_type=content_type)


class HTTPException(Response, Exception):
    status_code = 500

    def __init__(self, *, headers=None, reason=None, body=None, text=None, content_type=None):
        if body is not None:
            _refuse("an HTTP exception with a body")
        Response.__init__(self, status=self.status_code, reason=reason, text=text, headers=headers, content_type=content_type)
        if self.body is None:
            Response.__init__(self, status=self.status_code, reason=reason, text=f"{self.status_code}: {self.reason}", headers=headers, content_type=content_type)
        Exception.__init__(self, self.reason)


for _n, _c in (("BadRequest", 400), ("Unauthorized", 401), ("Forbidden", 403), ("NotFound", 404), ("MethodNotAllowed", 405), ("InternalServerError", 500), ("ServiceUnavailable", 503)):
    globals()["HTTP" + _n] = type("HTTP" + _n, (HTTPException,), {"status_code": _c, "__module__": "aiohttp.web"})


class RouteDef:
    def __init__(self, method, path, handler):
        self.method, self.path, self.handler = method, path, handler
        for part in path.split("/"):
            if ("{" in part or "}" in part) and not (part[0] + part[-1] == "{}" and part[1:-1].isidentifier()):
                _refuse(f"the path {path!r}")


def get(path, handler, *, name=None, allow_head=True): return RouteDef("GET", path, handler)
def post(path, handler): return RouteDef("POST", path, handler)


def _match(pattern, path):
    a, b = pattern.split("/"), path.split("/")
    out = {}
    if len(a) != len(b):
        return None
    for x, y in zip(a, b):
        if x[:1] == "{":
            if not y:
                return None
            out[x[1:-1]] = y
        elif x != y:
            return None
    return out


class _Router:
    def __init__(self): self.table = []
    def add_get(self, p, h, **k): self.table.append(get(p, h))
    def add_post(self, p, h, **k): self.table.append(post(p, h))
    def add_routes(self, rs): self.table.extend(rs)


class Application(dict):
    __hash__ = object.__hash__

    def __init__(self):
        super().__init__()
        self.router, self.on_startup, self.on_cleanup = _Router(), [], []

    def add_routes(self, rs): self.router.add_routes(rs)

    async def _handle(self, method, path, query, headers, body):
        allowed = set()
        for r in self.router.table:
            m = _match(r.path, path)
            if m is None:
                continue
            if r.method != method and not (r.method == "GET" and method == "HEAD"):
                allowed |= {"GET", "HEAD"} if r.method == "GET" else {r.method}
                continue
            try:
                answer = await r.handler(Request(method, path, self, headers, m, query, body))
                if isinstance(answer, Response):
                    return answer
                logging.getLogger("aiohttp.server").error("Missing return statement on request handler")
                return HTTPInternalServerError()
            except HTTPException as e:
                return e
            except Exception:
                logging.getLogger("aiohttp.server").exception("Error handling request")
                return HTTPInternalServerError(text="500 Internal Server Error\n\nServer got itself in trouble", headers={"Connection": "close"})
        return HTTPMethodNotAllowed(headers={"Allow": ",".join(sorted(allowed))}) if allowed else HTTPNotFound()


class AppKey(str):
    def __new__(cls, name, t=None): return str.__new__(cls, name)


class AppRunner:
    def __init__(self, app, **kw): self.app, self.sites = app, []

    async def setup(self):
        for f in self.app.on_startup:
            await f(self.app)

    async def cleanup(self):
        for s in list(self.sites):
            await s.stop()
        for f in self.app.on_cleanup:
            await f(self.app)


class TCPSite:
    """A listening address. Only HTTP clients of this same process (`httpx`) can reach it."""

    def __init__(self, runner, host=None, port=None, **kw): self.runner, self.host, self.port = runner, host or "0.0.0.0", port or 8080

    async def start(self):
        if self.port in _loopback.servers:
            raise OSError(98, f"error while attempting to bind on address ({self.host!r}, {self.port}): address already in use")
        _loopback.servers[self.port] = self._serve
        self.runner.sites.append(self)

    async def stop(self):
        if self in self.runner.sites:
            self.runner.sites.remove(self)
            _loopback.servers.pop(self.port, None)

    async def _serve(self, method, path, query, headers, body):
        r = await self.runner.app._handle(method, path, query, headers, body)
        h = {k.lower(): v for k, v in r.headers.items()}
        data = b"" if method == "HEAD" or r.status in (204, 304) else r.body or b""
        if r.status not in (204, 304):
            h["content-length"] = str(len(r.body or b""))
            if r.body:
                h.setdefault("content-type", "application/octet-stream")
        return r.status, h, data


run_app = unavailable("aiohttp.web.run_app")
