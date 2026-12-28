# `surrogateescape` takes a whole run of characters or refuses it; the codecs that know it by themselves take its beginning.
import codecs

TEXTS = ['\udc80\u0130\U0010ffff', 'a\udc80\u0130', '\udc80\udcff', '\u0130\udc80', '\udc80\ud800', 'x\ud800\udc80\u0130', '\udc7f\udc80']
for encoding in ('cp1251', 'cp1252', 'cp437', 'koi8_r', 'latin-1', 'ascii', 'utf-8', 'utf-16-le', 'utf-32-be', 'gbk', 'shift_jis'):
    for handler in ('surrogateescape', 'surrogatepass', 'strict'):
        for text in TEXTS:
            try:
                got = text.encode(encoding, handler)
            except UnicodeError as e:
                got = e.encoding, e.start, e.end, e.reason
            print(encoding, handler, ascii(text), got)

for text in TEXTS:
    try:
        print(codecs.surrogateescape_errors(UnicodeEncodeError('x', text, 0, len(text), 'why')) if hasattr(codecs, 'surrogateescape_errors')
              else codecs.lookup_error('surrogateescape')(UnicodeEncodeError('x', text, 0, len(text), 'why')))
    except UnicodeError as e:
        print(type(e).__name__, e.start, e.end)
