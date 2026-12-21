"""Server-side types of aiohttp; there are no sockets, so servers cannot be started."""
from aiohttp import web
from _unsupported import unavailable_class


class ClientError(Exception): pass


ClientSession = unavailable_class("aiohttp.ClientSession")
