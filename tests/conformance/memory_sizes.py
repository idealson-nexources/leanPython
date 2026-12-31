# Sizes that no machine has, asked for with no limit set: an error at once, never the end of the process.
import array, collections, ctypes, io, itertools, mmap, os, random, struct, tempfile

T = 10**12


def past(f, n, x):
    f.seek(n)
    return f.write(x)


def hole():
    f = tempfile.TemporaryFile()
    f.truncate(T)
    return f


CASES = """
io.BytesIO().truncate(T)
past(io.BytesIO(),T,b'x')
past(io.BytesIO(b'abc'),T,b'x')
past(io.StringIO(),T,'x')
past(io.StringIO(),2**62,'x')
len(mmap.mmap(hole().fileno(),0))
mmap.mmap(hole().fileno(),0)[-1]
mmap.mmap(hole().fileno(),0)[:]
mmap.mmap(hole().fileno(),0)[::2]
mmap.mmap(-1,100)[3::2**62]
mmap.mmap(-1,100)[::-2**62]
mmap.mmap(-1,5000)[1:9:3]
bytes(9)[::2**62], [1,2][::2**62], array.array('q',[1,2])[::-2**62], memoryview(b'ab')[::2**62].tobytes()
hole().read()
os.pread(hole().fileno(),T//10,0)
os.read(os.open('/dev/zero',0),T)
open('/dev/zero','rb').read(T)
bytearray(T)
bytes(T)
bytearray(b'a').__imul__(T)
'%*d'%(T,1)
b'%*d'%(T,1)
'%.*f'%(T,1.5)
format(1,'1000000000000')
'a'.ljust(T)
'a'.zfill(T)
b'a'.center(T)
1<<10*T
1<<2**62
1<<2**70
0<<2**70
list(range(T))
[0]*T
(0,)*T
list(itertools.repeat(0,T))
tuple(itertools.repeat(0,T))
bytes(itertools.repeat(0,T))
itertools.product(range(3),repeat=T)
itertools.product([],repeat=T)
itertools.permutations([1],T)
itertools.combinations([1],T)
itertools.combinations_with_replacement([1],T)
itertools.tee([1],T)
array.array('q',[1])*T
(1).to_bytes(T,'big')
os.urandom(T//10)
random.randbytes(T//10)
struct.pack('1000000000000x')
struct.pack('1000000000000s',b'a')
ctypes.create_string_buffer(T)
'a'*T
'a'.join(['']*T)
"""
for case in CASES.split("\n"):
    if case:
        try:
            print(case, "->", repr(eval(case))[:60])
        except (MemoryError, OverflowError, ValueError, OSError) as e:
            print(case, "->", type(e).__name__, e)

# Counts of bits that do not fit in 32 bits, where the numbers are small enough.
print((1 << 40) >> 10**12, -5 >> 10**12, 1 ** (5 * 10**9), (-1) ** (5 * 10**9 + 1), 0 << 5 * 10**9)
print([n.bit_count() for n in (0, 1, -1, 255, 256, -(10**30), 2**200 - 1)])
