# A carriage return at the end of a write is not held back.
from email.feedparser import BufferedSubFile
from io import StringIO

for newline in (None, "", "\n", "\r", "\r\n"):
    s = StringIO(newline=newline)
    s.write("a\r")
    print(repr(newline), repr(s.getvalue()), s.tell(), s.newlines)
    s.write("\nb\r")
    print(repr(s.getvalue()), s.tell(), s.newlines)
    s.seek(0)
    print(s.readlines())
    s.seek(0)
    s.truncate()
    s.write("c")
    print(repr(s.getvalue()))

b = BufferedSubFile()
for part in ("a\r", "b\n", "c\r", "\n", "d"):
    b.push(part)
b.close()
print(list(b))
