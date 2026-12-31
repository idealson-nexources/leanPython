# Operations on large texts and bytes when the system refuses memory: each gives its result or raises MemoryError; none ends the process.
# How much each needs is not that of CPython, so only this is printed.
import os
import resource
import sys

N = 12_000_000
s = "ab" * (N // 2)
b = b"ab" * (N // 2)
e = "\xe9" * (N // 2)

import base64, binascii, collections, array, io, json, pickle, re

CASES = """
'a'*(2*N) | 'ab'*N | '\\xe9'*N | '\\ud800'*(N//4) | b'a'*(2*N) | s+s | s*3 | e*3 | b*3
''.join([s,s]) | '-'.join((s,s,s)) | b''.join([b,b]) | '{}{}'.format(s,s) | '%s%s'%(s,s) | f'{s}x' | f'{s:>24000000}' | '{:>24000000}'.format(s)
'%024000000d'%1 | format(1,'024000000d') | format(1,'0100000,') | format('x','^24000000') | 'x'.zfill(2*N) | s.ljust(2*N) | s.center(2*N) | b.ljust(2*N)
s.encode('utf-16') | s.encode('utf-32') | e.encode('utf-16') | s.encode('latin-1') | s[:N//8].encode('utf-7') | s[:N//8].encode('cp1252') | b.decode('utf-16') | b.decode('latin-1')
repr(s) | repr(e) | ascii(e) | repr(b) | s[::-1] | e[::-1] | s[::2] | s[1:] | e[1:] | b[::-1] | b[1:]
s[:N//4].translate({97:'cc'}) | s.translate({97:'c'}) | s.partition('zz') | s.rpartition('b') | s.split('zz') | s.rsplit('zz',1) | b.partition(b'zz')
s.removeprefix('a') | s.removesuffix('b') | s.isidentifier() | 'zz' in s | s.replace('a','bb') | s.upper() | s[:N//4].title() | e.lower()
b.upper() | b.title() | b.capitalize() | b.expandtabs() | b.strip(b'b') | b.translate(None,b'z') | b.translate(bytes(256)) | b.hex() | b.hex(':') | bytes.fromhex(s)
list(b[:N//8]) | memoryview(b).tobytes() | [0]*(N//4)+[1] | (1).to_bytes(2*N,'big') | os.urandom(N) | hex(1<<(4*N)) | bin(1<<(N//2))
array.array('q',bytes(N)) | array.array('q',[1])*(N//8) | collections.deque([0])*(N//10)
json.dumps(s) | json.dumps([s]) | json.loads('"'+s+'"') | re.sub('a','bb',s[:N//4]) | re.split('z',s) | re.findall('zz',s)
base64.b64encode(b) | base64.b64decode(b) | binascii.hexlify(b) | binascii.unhexlify(b) | pickle.dumps(b) | pickle.dumps(s)
io.StringIO(s).readline() | io.BytesIO().write(b) | io.StringIO().write(s) | open('/dev/null','w').write(s)
"""


def used():
    with open("/proc/self/statm") as f:
        return int(f.read().split()[0]) * resource.getpagesize()


def under(code, room):
    """How a child ends that computes `code` with `room` bytes more than it has."""
    pid = os.fork()
    if pid == 0:
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, 2)
        try:
            resource.setrlimit(resource.RLIMIT_AS, (used() + room, resource.getrlimit(resource.RLIMIT_AS)[1]))
            eval(code)
        except MemoryError:
            os._exit(0)
        except BaseException:
            os._exit(1)
        os._exit(0)
    return os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])


if os.path.exists("/proc/self/statm"):
    for case in CASES.replace("\n", "|").split("|"):
        if case := case.strip():
            code = compile(case, "case", "eval")
            for k in 1, 2, 3, 4, 6, 9:
                if end := under(code, k * N):
                    print(case, k, "ends with", end)
print("done")
