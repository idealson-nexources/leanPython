"""Types of httpx; requests reach `aiohttp` servers of this process, anything else fails with ConnectError."""
import _loopback
from urllib.parse import parse_qsl, urlencode, urlsplit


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
        self.status_code, self.headers, self.request = status_code, Headers(headers or {}), request
        self.content = j.dumps(json).encode() if json is not None else text.encode() if text is not None else content

    @property
    def text(self): return self.content.decode()
    @property
    def is_success(self): return 200 <= self.status_code < 300

    def json(self):
        import json
        return json.loads(self.content)

    def raise_for_status(self):
        if self.is_success:
            return self
        kind = "Client error" if self.status_code < 500 else "Server error"
        raise HTTPStatusError(f"{kind} '{self.status_code}' for url '{self.request.url if self.request else ''}'", request=self.request, response=self)


async def _send(method, url, *, params=None, headers=None, content=None, json=None, data=None, **kw):
    if json is not None:
        import json as j
        content, headers = j.dumps(json).encode(), {"content-type": "application/json", **(headers or {})}
    elif data is not None:
        content = urlencode(data).encode()
    if isinstance(content, str):
        content = content.encode()
    req = Request(method, url, headers, content)
    u = urlsplit(str(url))
    if u.scheme not in ("http", "https"):
        raise UnsupportedProtocol("Request URL is missing an 'http://' or 'https://' protocol.", request=req)
    serve = _loopback.servers.get(u.port or 80) if u.scheme == "http" and u.hostname in ("127.0.0.1", "localhost", "::1") else None
    if serve is None:
        raise ConnectError("All connection attempts failed", request=req)
    query = {**dict(parse_qsl(u.query)), **{k: str(v) for k, v in (params or {}).items()}}
    status, h, body = await serve(req.method, u.path or "/", query, req.headers, req.content)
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
    def __init__(self, *, base_url="", headers=None, **kw): self._base, self.headers = str(base_url).rstrip("/"), Headers(headers or {})

    def _args(self, url, kw):
        return (self._base + url if url.startswith("/") else url), {**kw, "headers": {**self.headers, **(kw.get("headers") or {})}}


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
