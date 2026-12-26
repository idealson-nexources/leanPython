"""io.TextIOWrapper.reconfigure after each pair of operations: refused only while a chunk that was read is there."""
import io,itertools
ops={'read':lambda f:f.read(),'read1':lambda f:f.read(1),'read2':lambda f:f.read(2),'line':lambda f:f.readline(),'lines':lambda f:list(f),'seek0':lambda f:f.seek(0),'end':lambda f:f.seek(0,2),'cur':lambda f:f.seek(0,1),'tell':lambda f:f.tell(),'seek1':lambda f:f.seek(1),'write':lambda f:f.write('q'),'next':lambda f:next(f),'flush':lambda f:f.flush(),'trunc':lambda f:f.truncate(3)}
for n in 1, 2:
    for c in itertools.product(ops,repeat=n):
      for data in b'ab\nc',b'':
        for nl in (None,''):
            f=io.TextIOWrapper(io.BytesIO(data),encoding='latin-1',newline=nl); r=[]
            for o in c:
                try:r.append(ops[o](f))
                except Exception as e:r.append(type(e).__name__)
            try:f.reconfigure(encoding='utf-8');x='ok'
            except Exception as e:x=type(e).__name__
            try:y=f.read()
            except Exception as e:y=type(e).__name__
            print(c,data,nl,r,x,y)
