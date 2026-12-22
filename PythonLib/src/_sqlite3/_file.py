"""SQLite 3 database files: whole-file reader and writer for the format of https://www.sqlite.org/fileformat2.html."""
import struct

PAGE = 4096
MAGIC = b"SQLite format 3\0"


def varint(n):
    if n < 0:
        n += 1 << 64
    if n >> 56:
        out = [n & 255]
        n >>= 8
        for _ in range(8):
            out.append(128 | n & 127)
            n >>= 7
        return bytes(reversed(out))
    out = [n & 127]
    while n := n >> 7:
        out.append(128 | n & 127)
    return bytes(reversed(out))


def read_varint(b, i):
    n = 0
    for k in range(8):
        c = b[i + k]
        n = n << 7 | c & 127
        if c < 128:
            return n, i + k + 1
    n = n << 8 | b[i + 8]
    return (n - (1 << 64) if n >> 63 else n), i + 9


def encode_record(values):
    head, body = bytearray(), bytearray()
    for v in values:
        if v is None:
            head += b"\0"
        elif type(v) is int:
            if v == 0 or v == 1:
                head.append(8 + v)
                continue
            for code, size in ((1, 1), (2, 2), (3, 3), (4, 4), (5, 6), (6, 8)):
                if -(1 << 8 * size - 1) <= v < 1 << 8 * size - 1:
                    head.append(code)
                    body += v.to_bytes(size, "big", signed=True)
                    break
        elif type(v) is float:
            head.append(7)
            body += struct.pack(">d", v)
        elif type(v) is str:
            v = v.encode()
            head += varint(13 + 2 * len(v))
            body += v
        else:
            head += varint(12 + 2 * len(v))
            body += v
    n = len(head) + 1
    if n > 127:
        n = len(head) + len(varint(n + 1))
    return varint(n) + bytes(head) + bytes(body)


_INTS = {1: 1, 2: 2, 3: 3, 4: 4, 5: 6, 6: 8}


def decode_record(b, encoding="utf-8"):
    end, i = read_varint(b, 0)
    p, out = end, []
    while i < end:
        t, i = read_varint(b, i)
        if t == 0:
            out.append(None)
        elif t in _INTS:
            n = _INTS[t]
            out.append(int.from_bytes(b[p:p + n], "big", signed=True))
            p += n
        elif t == 7:
            out.append(struct.unpack(">d", b[p:p + 8])[0])
            p += 8
        elif t in (8, 9):
            out.append(t - 8)
        else:
            n = (t - 12) // 2
            v = bytes(b[p:p + n])
            out.append(v.decode(encoding) if t & 1 else v)
            p += n
    return out


def _local(size, usable, index):
    """Bytes of a payload kept in the b-tree page itself."""
    top = (usable - 12) * 64 // 255 - 23 if index else usable - 35
    if size <= top:
        return size
    least = (usable - 12) * 32 // 255 - 23
    k = least + (size - least) % (usable - 4)
    return k if k <= top else least


class Reader:
    def __init__(self, data):
        if data[:16] != MAGIC:
            raise ValueError("file is not a database")
        self.data = data
        size = int.from_bytes(data[16:18], "big")
        self.size = 65536 if size == 1 else size
        self.usable = self.size - data[20]
        self.encoding = {2: "utf-16-le", 3: "utf-16-be"}.get(int.from_bytes(data[56:60], "big"), "utf-8")
        self.user_version = int.from_bytes(data[60:64], "big", signed=True)
        self.counter = int.from_bytes(data[24:28], "big")
        self.cookie = int.from_bytes(data[40:44], "big")

    def table(self, root):
        """(rowid, values) for each row of the table b-tree at page `root`."""
        out, todo = [], [root]
        while todo:
            n = todo.pop()
            page = self.data[(n - 1) * self.size:n * self.size]
            h = 100 if n == 1 else 0
            kind, count = page[h], int.from_bytes(page[h + 3:h + 5], "big")
            if kind == 5:
                kids = []
                for k in range(count):
                    c = int.from_bytes(page[h + 12 + 2 * k:h + 14 + 2 * k], "big")
                    kids.append(int.from_bytes(page[c:c + 4], "big"))
                kids.append(int.from_bytes(page[h + 8:h + 12], "big"))
                todo.extend(reversed(kids))
            elif kind == 13:
                for k in range(count):
                    c = int.from_bytes(page[h + 8 + 2 * k:h + 10 + 2 * k], "big")
                    size, c = read_varint(page, c)
                    rowid, c = read_varint(page, c)
                    here = _local(size, self.usable, False)
                    body = page[c:c + here]
                    if here < size:
                        body = bytearray(body)
                        nxt = int.from_bytes(page[c + here:c + here + 4], "big")
                        while nxt and len(body) < size:
                            at = (nxt - 1) * self.size
                            nxt = int.from_bytes(self.data[at:at + 4], "big")
                            body += self.data[at + 4:at + min(self.usable, 4 + size - len(body))]
                        body = bytes(body)
                    out.append((rowid, decode_record(body, self.encoding)))
            else:
                raise ValueError("database disk image is malformed")
        return out


class Writer:
    def __init__(self):
        self.pages = [None]

    def _new(self, page):
        self.pages.append(page)
        return len(self.pages)

    def _cell(self, head, payload, index):
        here = _local(len(payload), PAGE, index)
        if here == len(payload):
            return head + payload
        first = len(self.pages) + 1
        rest = payload[here:]
        for i in range(0, len(rest), PAGE - 4):
            more = i + PAGE - 4 < len(rest)
            n = len(self.pages) + 2 if more else 0
            self._new((n.to_bytes(4, "big") + rest[i:i + PAGE - 4]).ljust(PAGE, b"\0"))
        return head + payload[:here] + first.to_bytes(4, "big")

    @staticmethod
    def _page(kind, cells, right=None, header=b""):
        page = bytearray(PAGE)
        h = len(header)
        page[:h] = header
        at, ptrs = PAGE, bytearray()
        for c in cells:
            at -= len(c)
            page[at:at + len(c)] = c
            ptrs += at.to_bytes(2, "big")
        top = bytes([kind, 0, 0]) + len(cells).to_bytes(2, "big") + (at % 65536).to_bytes(2, "big") + b"\0"
        if right is not None:
            top += right.to_bytes(4, "big")
        page[h:h + len(top)] = top
        page[h + len(top):h + len(top) + len(ptrs)] = ptrs
        return bytes(page)

    def table(self, rows, first=False):
        """Write rows sorted by rowid; returns the root page. `first`: the root is page 1, behind the file header."""
        room = PAGE - 8 - (100 if first else 0)
        groups, cur, used = [], [], 0
        for rowid, values in rows:
            p = encode_record(values)
            c = self._cell(varint(len(p)) + varint(rowid), p, False)
            c = c.ljust(4, b"\0")
            if cur and used + len(c) + 2 > room:
                groups.append((cur, last))
                cur, used = [], 0
            cur.append(c)
            used += len(c) + 2
            last = rowid
        if not groups:
            return self._root(13, cur, None, first)
        groups.append((cur, last))
        level = [(self._new(self._page(13, cs)), key) for cs, key in groups]
        fan = 280
        while len(level) > fan:
            level = [self._interior(part) for part in _parts(level, fan)]
        cells = [n.to_bytes(4, "big") + varint(k) for n, k in level[:-1]]
        return self._root(5, cells, level[-1][0], first)

    def _interior(self, kids):
        cells = [n.to_bytes(4, "big") + varint(k) for n, k in kids[:-1]]
        return self._new(self._page(5, cells, kids[-1][0])), kids[-1][1]

    def _root(self, kind, cells, right, first):
        if not first:
            return self._new(self._page(kind, cells, right))
        self.first = kind, cells, right
        return 1

    def index(self, entries):
        """Write index records already in order; returns the root page."""
        cells = []
        for values in entries:
            p = encode_record(values)
            cells.append(self._cell(varint(len(p)), p, True).ljust(4, b"\0"))
        kids, kind = None, 10
        while True:
            # one level: pages of cells, with one cell between neighbours moved up as divider
            room = PAGE - (8 if kids is None else 12)
            extra = 2 if kids is None else 6
            pages, dividers, cur, used = [], [], [], 0
            for i, c in enumerate(cells):
                if cur and used + len(c) + extra > room:
                    if i == len(cells) - 1:
                        # keep one cell for the last page
                        dividers.append(cur.pop())
                        pages.append(cur)
                        cur, used = [i], len(c) + extra
                        continue
                    pages.append(cur)
                    dividers.append(i)
                    cur, used = [], 0
                    continue
                cur.append(i)
                used += len(c) + extra
            pages.append(cur)
            roots = []
            for ids in pages:
                if kids is None:
                    roots.append(self._new(self._page(10, [cells[i] for i in ids])))
                else:
                    at = (ids[-1] + 1) if ids else 0
                    roots.append(self._new(self._page(2, [kids[i].to_bytes(4, "big") + cells[i] for i in ids], kids[at])))
            if len(roots) == 1:
                return roots[0]
            cells, kids = [cells[i] for i in dividers], roots

    def finish(self, user_version, counter, cookie):
        header = (MAGIC + PAGE.to_bytes(2, "big") + bytes([1, 1, 0, 64, 32, 32])
                  + struct.pack(">12I", counter, len(self.pages), 0, 0, cookie, 4, 0, 0, 1, user_version & 0xFFFFFFFF, 0, 0)
                  + bytes(20) + struct.pack(">2I", counter, 3045000))
        kind, cells, right = self.first
        self.pages[0] = self._page(kind, cells, right, header)
        return b"".join(self.pages)


def _parts(xs, n):
    """Split into runs of at most `n`, none of length one."""
    out = [xs[i:i + n] for i in range(0, len(xs), n)]
    if len(out) > 1 and len(out[-1]) == 1:
        out[-1].insert(0, out[-2].pop())
    return out
