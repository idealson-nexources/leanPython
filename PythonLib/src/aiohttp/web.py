"""Requests, responses and routing tables."""
import json as _json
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


for _n, _c in (("BadRequest", 400), ("Unauthorized", 401), ("Forbidden", 403), ("NotFound", 404), ("InternalServerError", 500), ("ServiceUnavailable", 503)):
    globals()["HTTP" + _n] = type("HTTP" + _n, (HTTPException,), {"status_code": _c, "__module__": "aiohttp.web"})


class RouteDef:
    def __init__(self, method, path, handler): self.method, self.path, self.handler = method, path, handler


def get(path, handler, **kw): return RouteDef("GET", path, handler)
def post(path, handler, **kw): return RouteDef("POST", path, handler)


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


class AppKey(str):
    def __new__(cls, name, t=None): return str.__new__(cls, name)


class AppRunner:
    def __init__(self, app, **kw): self.app = app
    async def setup(self): pass
    async def cleanup(self): pass


class TCPSite:
    def __init__(self, runner, host=None, port=None, **kw): self.host, self.port = host, port
    async def start(self): raise OSError("network access is not available in LeanPython")
    async def stop(self): pass


run_app = unavailable("aiohttp.web.run_app")
