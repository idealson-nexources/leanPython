import io

QUOTE_MINIMAL, QUOTE_ALL, QUOTE_NONNUMERIC, QUOTE_NONE, QUOTE_STRINGS, QUOTE_NOTNULL = range(6)


class Error(Exception):
    pass


class Dialect:
    delimiter = ","
    quotechar = '"'
    escapechar = None
    doublequote = True
    skipinitialspace = False
    lineterminator = "\r\n"
    quoting = QUOTE_MINIMAL
    strict = False


class excel(Dialect):
    pass


class excel_tab(excel):
    delimiter = "\t"


class unix_dialect(Dialect):
    quoting = QUOTE_ALL
    lineterminator = "\n"


_dialects = {"excel": excel, "excel-tab": excel_tab, "unix": unix_dialect}


def register_dialect(name, dialect=excel, **kw):
    _dialects[name] = _dialect(dialect, kw)


def unregister_dialect(name):
    if _dialects.pop(name, None) is None:
        raise Error("unknown dialect")


def get_dialect(name):
    if name not in _dialects:
        raise Error("unknown dialect")
    return _dialect(name, {})


list_dialects = lambda: list(_dialects)


def _dialect(d, kw):
    if isinstance(d, str):
        if d not in _dialects:
            raise Error("unknown dialect")
        d = _dialects[d]
    r = Dialect()
    for n in ("delimiter", "quotechar", "escapechar", "doublequote", "skipinitialspace", "lineterminator", "quoting", "strict"):
        setattr(r, n, kw.pop(n) if n in kw else getattr(d, n, getattr(Dialect, n)))
    if kw:
        raise TypeError(f"this function got an unexpected keyword argument '{next(iter(kw))}'")
    if not isinstance(r.delimiter, str) or len(r.delimiter) != 1:
        raise TypeError('"delimiter" must be a 1-character string')
    if r.quotechar is None and r.quoting != QUOTE_NONE:
        raise TypeError("quotechar must be set if quoting enabled")
    return r


class reader:
    def __init__(self, f, dialect="excel", **kw):
        self._it, self.dialect, self.line_num = iter(f), _dialect(dialect, kw), 0

    def __iter__(self):
        return self

    def __next__(self):
        d = self.dialect
        delim, quote, esc = d.delimiter, d.quotechar if d.quoting != QUOTE_NONE else None, d.escapechar
        row, cur, quoted, state = [], [], False, 0  # 0 start of field, 1 in field, 2 in quotes, 3 quote seen inside quotes

        def end():
            s = "".join(cur)
            row.append(float(s) if d.quoting == QUOTE_NONNUMERIC and not quoted else s)
            cur.clear()
        while True:
            try:
                line = next(self._it)
            except StopIteration:
                if state == 2:
                    if d.strict:
                        raise Error("unexpected end of data") from None
                    end()
                    return row
                raise
            if not isinstance(line, str):
                raise Error(f"iterator should return strings, not {type(line).__name__} (the file should be opened in text mode)")
            self.line_num += 1
            i, n = 0, len(line)
            while i < n:
                c = line[i]
                i += 1
                if state == 2:
                    if c == esc and i < n:
                        cur.append(line[i])
                        i += 1
                    elif c == quote:
                        state = 3 if d.doublequote else 1
                    else:
                        cur.append(c)
                    continue
                if state == 3:
                    if c == quote:
                        cur.append(c)
                        state = 2
                        continue
                    if c not in (delim, "\r", "\n") and d.strict:
                        raise Error(f"'{delim}' expected after '{quote}'")
                    state = 1
                if c in "\r\n":
                    if line[i:].strip("\r\n"):
                        raise Error("new-line character seen in unquoted field - do you need to open the file with newline=''?")
                    break
                if c == delim:
                    end()
                    quoted, state = False, 0
                elif state == 0 and c == quote:
                    quoted, state = True, 2
                elif state == 0 and c == " " and d.skipinitialspace:
                    pass
                elif c == esc and i < n:
                    cur.append(line[i])
                    i += 1
                    state = 1
                else:
                    cur.append(c)
                    state = 1
            if state == 2:
                continue
            if row or cur or quoted or state:
                end()
            return row


class writer:
    def __init__(self, f, dialect="excel", **kw):
        self._w, self.dialect = f.write, _dialect(dialect, kw)

    def _field(self, v, alone):
        d = self.dialect
        s = "" if v is None else repr(v) if isinstance(v, float) else str(v)
        q = d.quoting
        num = isinstance(v, (int, float))
        special = [c for c in (d.delimiter, d.quotechar, d.escapechar, "\r", "\n", *d.lineterminator) if c]
        if q == QUOTE_NONE:
            if alone and not s:
                raise Error("single empty field record must be quoted")
            r = []
            for c in s:
                if c in special:
                    if not d.escapechar:
                        raise Error("need to escape, but no escapechar set")
                    r.append(d.escapechar)
                r.append(c)
            return "".join(r)
        if (q == QUOTE_ALL or q == QUOTE_NONNUMERIC and not num or q == QUOTE_STRINGS and isinstance(v, str) or q == QUOTE_NOTNULL and v is not None
                or alone and not s or any(c in s for c in special) or s[:1] == " " and d.skipinitialspace):
            if d.escapechar:
                s = s.replace(d.escapechar, d.escapechar * 2)
            if d.quotechar in s:
                if not d.doublequote and not d.escapechar:
                    raise Error("need to escape, but no escapechar set")
                s = s.replace(d.quotechar, (d.quotechar if d.doublequote else d.escapechar) + d.quotechar)
            return d.quotechar + s + d.quotechar
        return s

    def writerow(self, row):
        try:
            row = list(row)
        except TypeError:
            raise Error(f"iterable expected, not {type(row).__name__}") from None
        return self._w(self.dialect.delimiter.join([self._field(v, len(row) == 1) for v in row]) + self.dialect.lineterminator)

    def writerows(self, rows):
        for r in rows:
            self.writerow(r)


class DictReader:
    def __init__(self, f, fieldnames=None, restkey=None, restval=None, dialect="excel", *a, **kw):
        self._names, self.restkey, self.restval, self.reader, self.dialect = fieldnames, restkey, restval, reader(f, dialect, *a, **kw), dialect

    line_num = property(lambda s: s.reader.line_num)

    @property
    def fieldnames(self):
        if self._names is None:
            self._names = next(self.reader, None)
        return self._names

    @fieldnames.setter
    def fieldnames(self, v):
        self._names = v

    def __iter__(self):
        return self

    def __next__(self):
        names = self.fieldnames or []
        row = next(self.reader)
        while not row:
            row = next(self.reader)
        d = dict(zip(names, row))
        if len(names) < len(row):
            d[self.restkey] = row[len(names):]
        for k in names[len(row):]:
            d[k] = self.restval
        return d


class DictWriter:
    def __init__(self, f, fieldnames, restval="", extrasaction="raise", dialect="excel", *a, **kw):
        if extrasaction.lower() not in ("raise", "ignore"):
            raise ValueError(f"extrasaction ({extrasaction}) must be 'raise' or 'ignore'")
        self.fieldnames, self.restval, self.extrasaction, self.writer = list(fieldnames), restval, extrasaction.lower(), writer(f, dialect, *a, **kw)

    def writeheader(self):
        return self.writer.writerow(self.fieldnames)

    def _row(self, d):
        if self.extrasaction == "raise":
            bad = [k for k in d if k not in self.fieldnames]
            if bad:
                raise ValueError("dict contains fields not in fieldnames: " + ", ".join(map(repr, bad)))
        return [d.get(k, self.restval) for k in self.fieldnames]

    def writerow(self, d):
        return self.writer.writerow(self._row(d))

    def writerows(self, ds):
        return self.writer.writerows(map(self._row, ds))


def field_size_limit(n=None):
    return 131072
