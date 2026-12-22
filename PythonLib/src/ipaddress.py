"""IPv4/IPv6 addresses and networks."""
import functools


class AddressValueError(ValueError): pass
class NetmaskValueError(ValueError): pass


def ip_address(address):
    for c in (IPv4Address, IPv6Address):
        try:
            return c(address)
        except (AddressValueError, NetmaskValueError):
            pass
    raise ValueError(f"{address!r} does not appear to be an IPv4 or IPv6 address")


def ip_network(address, strict=True):
    for c in (IPv4Network, IPv6Network):
        try:
            return c(address, strict)
        except (AddressValueError, NetmaskValueError):
            pass
    raise ValueError(f"{address!r} does not appear to be an IPv4 or IPv6 network")


@functools.total_ordering
class _Address:
    __slots__ = ("_ip",)

    def __init__(self, address):
        n = self.max_prefixlen
        if isinstance(address, int):
            if address < 0:
                raise AddressValueError(f"{address} (< 0) is not permitted as an IPv{self.version} address")
            if address >> n:
                raise AddressValueError(f"{address} (>= 2**{n}) is not permitted as an IPv{self.version} address")
            self._ip = address
        elif isinstance(address, bytes):
            if len(address) != n // 8:
                raise AddressValueError(f"{address!r} (len {len(address)} != {n // 8}) is not permitted as an IPv{self.version} address")
            self._ip = int.from_bytes(address, "big")
        else:
            s = str(address)
            if "/" in s:
                raise AddressValueError(f"Unexpected '/' in {address!r}")
            self._ip = self._parse(s)

    def __int__(self):
        return self._ip

    def __eq__(self, o):
        return isinstance(o, _Address) and (self.version, self._ip) == (o.version, o._ip)

    def __lt__(self, o):
        if not isinstance(o, _Address):
            return NotImplemented
        if self.version != o.version:
            raise TypeError(f"{self} and {o} are not of the same version")
        return self._ip < o._ip

    def __hash__(self):
        return hash(hex(self._ip))

    def __add__(self, n):
        return type(self)(self._ip + n)

    def __sub__(self, n):
        return type(self)(self._ip - n)

    def __repr__(self):
        return f"{type(self).__name__}({str(self)!r})"

    @property
    def packed(self):
        return self._ip.to_bytes(self.max_prefixlen // 8, "big")

    @property
    def compressed(self):
        return str(self)

    def _in(self, *nets):
        return any(self in type(self)._net(n) for n in nets)

    @property
    def is_unspecified(self):
        return self._ip == 0

    @property
    def is_global(self):
        return not self.is_private


class IPv4Address(_Address):
    __slots__ = ()
    version, max_prefixlen = 4, 32

    @staticmethod
    def _parse(s):
        p = s.split(".")
        if len(p) != 4:
            raise AddressValueError(f"Expected 4 octets in {s!r}")
        r = 0
        for o in p:
            if not o:
                raise AddressValueError(f"Empty octet not permitted in {s!r}")
            if not (o.isascii() and o.isdigit()):
                raise AddressValueError(f"Only decimal digits permitted in {o!r} in {s!r}")
            if len(o) > 3:
                raise AddressValueError(f"At most 3 characters permitted in {o!r} in {s!r}")
            if o != "0" and o[0] == "0":
                raise AddressValueError(f"Leading zeros are not permitted in {o!r} in {s!r}")
            if int(o) > 255:
                raise AddressValueError(f"Octet {int(o)} (> 255) not permitted in {s!r}")
            r = r * 256 + int(o)
        return r

    def __str__(self):
        return ".".join(map(str, self.packed))

    exploded = property(__str__)
    is_loopback = property(lambda s: s._in("127.0.0.0/8"))
    is_multicast = property(lambda s: s._in("224.0.0.0/4"))
    is_link_local = property(lambda s: s._in("169.254.0.0/16"))
    is_reserved = property(lambda s: s._in("240.0.0.0/4"))
    is_private = property(lambda s: s._in("0.0.0.0/8", "10.0.0.0/8", "127.0.0.0/8", "169.254.0.0/16", "172.16.0.0/12", "192.0.0.0/29", "192.0.0.170/31",
                                          "192.0.2.0/24", "192.168.0.0/16", "198.18.0.0/15", "198.51.100.0/24", "203.0.113.0/24", "240.0.0.0/4"))


class IPv6Address(_Address):
    __slots__ = ()
    version, max_prefixlen = 6, 128

    @staticmethod
    def _parse(s):
        if not s:
            raise AddressValueError("Address cannot be empty")
        s0, s = s, s.split("%")[0]
        p = s.split(":")
        if len(p) < 3:
            raise AddressValueError(f"At least 3 parts expected in {s0!r}")
        if "." in p[-1]:
            v = IPv4Address(p.pop())._ip
            p += [f"{v >> 16:x}", f"{v & 0xffff:x}"]
        if s.count("::") > 1 or ":::" in s:
            raise AddressValueError(f"At most one '::' permitted in {s0!r}")
        if "::" in s:
            a, b = ":".join(p).split("::") if not s.startswith("::") else ("", ":".join(p)[2:])
            a, b = [x for x in a.split(":") if x], [x for x in b.split(":") if x]
            if len(a) + len(b) > 7:
                raise AddressValueError(f"Expected at most 7 other parts with '::' in {s0!r}")
            p = a + ["0"] * (8 - len(a) - len(b)) + b
        if len(p) != 8:
            raise AddressValueError(f"Exactly 8 parts expected without '::' in {s0!r}" if len(p) < 8 else f"At most 8 colons permitted in {s0!r}")
        r = 0
        for h in p:
            if not h or not set(h) <= set("0123456789abcdefABCDEF"):
                raise AddressValueError(f"Only hex digits permitted in {h!r} in {s0!r}")
            if len(h) > 4:
                raise AddressValueError(f"At most 4 characters permitted in {h!r} in {s0!r}")
            r = r << 16 | int(h, 16)
        return r

    @property
    def exploded(self):
        h = f"{self._ip:032x}"
        return ":".join(h[i:i + 4] for i in range(0, 32, 4))

    def __str__(self):
        g = [f"{self._ip >> 112 - 16 * i & 0xffff:x}" for i in range(8)]
        best, i = (0, 0), 0
        while i < 8:
            j = i
            while j < 8 and g[j] == "0":
                j += 1
            if j - i > best[1] - best[0]:
                best = (i, j)
            i = max(j, i + 1)
        a, b = best
        return ":".join(g) if b - a < 2 else ":".join(g[:a]) + "::" + ":".join(g[b:])

    @property
    def ipv4_mapped(self):
        return IPv4Address(self._ip & 0xffffffff) if self._ip >> 32 == 0xffff else None

    is_loopback = property(lambda s: s._ip == 1)
    is_multicast = property(lambda s: s._in("ff00::/8"))
    is_link_local = property(lambda s: s._in("fe80::/10"))
    is_private = property(lambda s: s.ipv4_mapped.is_private if s.ipv4_mapped else s._in(
        "::1/128", "::/128", "100::/64", "2001:2::/48", "2001:db8::/32", "2001:10::/28", "fc00::/7", "fe80::/10"))


@functools.total_ordering
class _Network:
    def __init__(self, address, strict=True):
        A = self._address_class
        n = A.max_prefixlen
        if isinstance(address, tuple):
            a, p = address
        elif isinstance(address, (int, bytes)):
            a, p = address, n
        else:
            a, _, p = str(address).partition("/")
            p = p or n
        ip = A(a)._ip
        try:
            p = int(p)
        except ValueError:
            m = A(p)._ip
            p = bin(m).count("1")
            if m != ((1 << p) - 1) << n - p:
                raise NetmaskValueError(f"{address!r} is not a valid netmask") from None
        if not 0 <= p <= n:
            raise NetmaskValueError(f"'{p}' is not a valid netmask")
        self.prefixlen = p
        mask = ((1 << p) - 1) << n - p
        if ip & mask != ip and strict:
            raise ValueError(f"{A(ip)}/{p} has host bits set")
        self.network_address = A(ip & mask)
        self.netmask = A(mask)
        self.hostmask = A((1 << n) - 1 ^ mask)
        self.broadcast_address = A(ip & mask | (1 << n - p) - 1)
        self.version = A.version
        self.num_addresses = 1 << n - p

    def __contains__(self, a):
        return a.version == self.version and self.network_address._ip <= a._ip <= self.broadcast_address._ip

    def __iter__(self):
        A = self._address_class
        for i in range(self.network_address._ip, self.broadcast_address._ip + 1):
            yield A(i)

    def __getitem__(self, i):
        return self._address_class((self.network_address if i >= 0 else self.broadcast_address)._ip + i + (i < 0))

    def hosts(self):
        a, b = self.network_address._ip, self.broadcast_address._ip
        if b - a > 1:
            a, b = a + 1, b - (self.version == 4)
        for i in range(a, b + 1):
            yield self._address_class(i)

    def subnets(self, prefixlen_diff=1, new_prefix=None):
        p = new_prefix or self.prefixlen + prefixlen_diff
        step = 1 << self._address_class.max_prefixlen - p
        for i in range(self.network_address._ip, self.broadcast_address._ip + 1, step):
            yield type(self)((i, p))

    def supernet(self, prefixlen_diff=1, new_prefix=None):
        if new_prefix is not None:
            if new_prefix > self.prefixlen:
                raise ValueError("new prefix must be shorter")
            prefixlen_diff = self.prefixlen - new_prefix
        if self.prefixlen == 0:
            return self
        p = self.prefixlen - prefixlen_diff
        if p < 0:
            raise ValueError(f"current prefixlen is {self.prefixlen}, cannot have a prefixlen_diff of {prefixlen_diff}")
        return type(self)((self.network_address._ip, p), strict=False)

    def supernet_of(self, o):
        return o.subnet_of(self)

    def address_exclude(self, o):
        if not o.subnet_of(self):
            raise ValueError(f"{o} not contained in {self}")
        s = self
        while s != o:
            a, b = s.subnets()
            yield b if o.subnet_of(a) else a
            s = a if o.subnet_of(a) else b

    with_netmask = property(lambda s: f"{s.network_address}/{s.netmask}")
    with_hostmask = property(lambda s: f"{s.network_address}/{s.hostmask}")
    max_prefixlen = property(lambda s: s._address_class.max_prefixlen)

    def overlaps(self, o):
        return self.network_address in o or o.network_address in self

    def subnet_of(self, o):
        return self.network_address in o and self.broadcast_address in o

    def __eq__(self, o):
        return isinstance(o, _Network) and (self.network_address, self.prefixlen) == (o.network_address, o.prefixlen)

    def __lt__(self, o):
        return (self.network_address, self.prefixlen) < (o.network_address, o.prefixlen)

    def __hash__(self):
        return hash((self.network_address, self.prefixlen))

    def __str__(self):
        return f"{self.network_address}/{self.prefixlen}"

    def __repr__(self):
        return f"{type(self).__name__}({str(self)!r})"

    @property
    def with_prefixlen(self):
        return str(self)

    @property
    def is_private(self):
        return self.network_address.is_private and self.broadcast_address.is_private


class IPv4Network(_Network):
    _address_class = IPv4Address


class IPv6Network(_Network):
    _address_class = IPv6Address


def _interface(A, N):
    class Interface(A):
        __slots__ = ("network",)

        def __init__(self, address):
            if isinstance(address, tuple):
                a, p = address
            else:
                a, _, p = str(address).partition("/") if not isinstance(address, (int, bytes)) else (address, "", "")
            A.__init__(self, a)
            self.network = N(f"{A(a)}/{p}" if p != "" else str(A(a)), strict=False)

        ip = property(lambda s: A(s._ip))
        netmask = property(lambda s: s.network.netmask)
        hostmask = property(lambda s: s.network.hostmask)
        with_prefixlen = property(lambda s: str(s))
        with_netmask = property(lambda s: f"{s.ip}/{s.netmask}")

        def __str__(self):
            return f"{A.__str__(self)}/{self.network.prefixlen}"

        def __eq__(self, o):
            return isinstance(o, Interface) and (self._ip, self.network) == (o._ip, o.network)

        def __hash__(self):
            return hash((self._ip, self.network))
    Interface.__name__ = Interface.__qualname__ = A.__name__.replace("Address", "Interface")
    return Interface


IPv4Interface, IPv6Interface = _interface(IPv4Address, IPv4Network), _interface(IPv6Address, IPv6Network)


def ip_interface(address):
    for c in (IPv4Interface, IPv6Interface):
        try:
            return c(address)
        except (AddressValueError, NetmaskValueError):
            pass
    raise ValueError(f"{address!r} does not appear to be an IPv4 or IPv6 interface")


def summarize_address_range(first, last):
    if first > last:
        raise ValueError("last IP address must be greater than first")
    N, n = (IPv4Network, 32) if first.version == 4 else (IPv6Network, 128)
    a, b = first._ip, last._ip
    while a <= b:
        k = min((a & -a).bit_length() - 1 if a else n, (b - a + 1).bit_length() - 1)
        yield N((a, n - k))
        a += 1 << k


def collapse_addresses(addresses):
    xs = sorted((ip_network(str(x)) for x in addresses), key=lambda x: (x.network_address, x.prefixlen))
    out = []
    for x in xs:
        if out and x.subnet_of(out[-1]):
            continue
        out.append(x)
        while len(out) > 1 and out[-1].prefixlen == out[-2].prefixlen and out[-1].supernet() == out[-2].supernet():
            out[-2:] = [out[-1].supernet()]
    return iter(out)


IPv4Address._net = functools.lru_cache(None)(IPv4Network)
IPv6Address._net = functools.lru_cache(None)(IPv6Network)
