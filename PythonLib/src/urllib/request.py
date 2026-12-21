"""Requests can be described but not sent: LeanPython has no network access."""
from urllib.error import URLError


class Request:
    def __init__(self, url, data=None, headers={}, method=None):
        self.full_url, self.data, self.headers, self.method = url, data, dict(headers), method

    def get_method(self): return self.method or ("GET" if self.data is None else "POST")
    def add_header(self, k, v): self.headers[k.capitalize()] = v


def urlopen(url, data=None, timeout=None, **kw):
    raise URLError("network access is not available in LeanPython")


def urlretrieve(url, *a, **k):
    return urlopen(url)
