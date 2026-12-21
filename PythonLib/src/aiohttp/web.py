"""Requests, responses and routing tables."""
import json as _json
import logging
import _loopback
from _unsupported import unavailable


class Request:
    def __init__(self, method="GET", path="/", app=None, headers=None, match_info=None, query=None, body=b""):
        self.method, self.path, self.app, self.headers = method, path, app, dict(headers or {})
        self.match_info, self.query, self._body = match_info or {}, query or {}, body

    async def read(self): return self._body
    async def text(self): return self._body.decode()
    async def json(self): return _json.loads(self._body)


class Response:
    def __init__(self, *, body=None, status=200, reason=None, text=None, headers=None, content_type=None, charset=None):
        self.status, self.reason, self.headers = status, reason, dict(headers or {})
        self.body = text.encode() if text is not None else body
        self.content_type = content_type or ("text/plain" if text is not None else "application/octet-stream")

    @property
    def text(self): return None if self.body is None else self.body.decode()


StreamResponse = Response


def json_response(data=None, *, status=200, dumps=_json.dumps, **kw):
    return Response(text=dumps(data), status=status, content_type="application/json")


class HTTPException(Response, Exception):
    status_code = 500

    def __init__(self, *, headers=None, reason=None, body=None, text=None, content_type=None):
        Response.__init__(self, status=self.status_code, reason=reason, text=text or f"{self.status_code}: {reason}", headers=headers)
        Exception.__init__(self, reason)


for _n, _c in (("BadRequest", 400), ("Unauthorized", 401), ("Forbidden", 403), ("NotFound", 404), ("MethodNotAllowed", 405), ("InternalServerError", 500), ("ServiceUnavailable", 503)):
    globals()["HTTP" + _n] = type("HTTP" + _n, (HTTPException,), {"status_code": _c, "__module__": "aiohttp.web"})


class RouteDef:
    def __init__(self, method, path, handler): self.method, self.path, self.handler = method, path, handler


def get(path, handler, **kw): return RouteDef("GET", path, handler)
def post(path, handler, **kw): return RouteDef("POST", path, handler)


def _match(pattern, path):
    a, b = pattern.split("/"), path.split("/")
    out = {}
    if len(a) != len(b):
        return None
    for x, y in zip(a, b):
        if x.startswith("{") and x.endswith("}"):
            out[x[1:-1].partition(":")[0]] = y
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

    def __init__(self, **kw):
        super().__init__()
        self.router, self.on_startup, self.on_cleanup = _Router(), [], []

    def add_routes(self, rs): self.router.add_routes(rs)

    async def _handle(self, method, path, query, headers, body):
        allowed = False
        for r in self.router.table:
            m = _match(r.path, path)
            if m is None:
                continue
            if r.method != method and not (r.method == "GET" and method == "HEAD"):
                allowed = True
                continue
            try:
                return await r.handler(Request(method, path, self, headers, m, query, body))
            except HTTPException as e:
                return e
            except Exception:
                logging.getLogger("aiohttp.server").exception("Error handling request")
                return HTTPInternalServerError(reason="Internal Server Error")
        return HTTPMethodNotAllowed(reason="Method Not Allowed") if allowed else HTTPNotFound(reason="Not Found")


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
        h = {"content-type": r.content_type + ("; charset=utf-8" if r.content_type == "text/plain" else ""), **{k.lower(): v for k, v in r.headers.items()}}
        data = r.body or b""
        h["content-length"] = str(len(data))
        return r.status, h, data


run_app = unavailable("aiohttp.web.run_app")
