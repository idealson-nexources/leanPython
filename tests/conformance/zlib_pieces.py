"""zlib: output asked for in small pieces, data left over, what may be done after the end."""
import random, zlib
r=random.Random(0)
def show(f):
    try: return f()
    except Exception as e: return f'{type(e).__name__}: {e}'
for wb in 15,31,-15:
  for name,raw in ('noise',r.randbytes(200)),('two',r.randbytes(70000)),('text',b'hello world, '*30),('empty',b''),('one',b'x'):
    for level in 0,9:
      c=zlib.compressobj(level,8,wb); whole=c.compress(raw)+c.flush()
      for extra in b'',b'more':
        for m in ((1,2,3,7,50,199,200,201) if len(raw)<1000 else (65535,65534,30000,4000)):
          d=zlib.decompressobj(wb); buf=whole+extra; out=b''; n=0
          while buf and not d.eof: out+=d.decompress(buf,m); buf=d.unconsumed_tail; n+=1
          print(wb,name,level,extra,m,out==raw,n,d.eof,d.unused_data,d.unconsumed_tail[:9],show(d.flush),d.unused_data,d.unconsumed_tail[:9],show(d.flush),d.unused_data,show(lambda:d.decompress(b'zz')),d.unused_data,d.unconsumed_tail[:9],show(d.copy)[:40] if isinstance(show(d.copy),str) else 'copy')
          d=zlib._ZlibDecompressor(wb); out=d.decompress(whole+extra,m); n=1
          while not d.eof: out+=d.decompress(b'',m); n+=1
          print('  ',out==raw,n,d.eof,d.needs_input,d.unused_data)
