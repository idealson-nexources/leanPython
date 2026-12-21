"""Types of httpx; every request fails with ConnectError because there is no network access."""


class HTTPError(Exception): pass


class RequestError(HTTPError):
    def __init__(self, message, *, request=None):
        super().__init__(message)
        self.request = request


class TransportError(RequestError): pass
class TimeoutException(TransportError): pass
class NetworkError(TransportError): pass
class ConnectError(NetworkError): pass


class HTTPStatusError(HTTPError):
    def __init__(self, message, *, request, response):
        super().__init__(message)
        self.request, self.response = request, response


class Request:
    def __init__(self, method, url, headers=None, content=None):
        self.method, self.url, self.headers, self.content = method.upper(), url, dict(headers or {}), content or b""


class Response:
    def __init__(self, status_code, *, headers=None, content=b"", text=None, json=None, request=None):
        import json as j
        self.status_code, self.headers, self.request = status_code, dict(headers or {}), request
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


def _refuse(method, url, **kw):
    raise ConnectError("network access is not available in LeanPython", request=Request(method, url))


class Client:
    def __init__(self, **kw): self._kw = kw
    def __enter__(self): return self
    def __exit__(self, *a): pass
    def close(self): pass
    def request(self, method, url, **kw): return _refuse(method, url)
    def get(self, url, **kw): return self.request("GET", url, **kw)
    def post(self, url, **kw): return self.request("POST", url, **kw)


class AsyncClient:
    def __init__(self, **kw): self._kw = kw
    async def __aenter__(self): return self
    async def __aexit__(self, *a): pass
    async def aclose(self): pass
    async def request(self, method, url, **kw): return _refuse(method, url)
    async def get(self, url, **kw): return await self.request("GET", url, **kw)
    async def post(self, url, **kw): return await self.request("POST", url, **kw)


class Timeout:
    def __init__(self, *a, **k): pass


def get(url, **kw): return _refuse("GET", url)
def post(url, **kw): return _refuse("POST", url)
