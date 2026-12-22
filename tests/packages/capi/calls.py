import re, sys
sys.path.insert(0, sys.argv[1])
import calls
calls.seteval(eval)
for part in 'abstract', 'num', 'str', 'seq', 'dict':
    for call, result in getattr(calls, part)():
        # without addresses, nor the places in CPython's own files
        result = re.sub('0x[0-9a-f]{6,}', '0x', str(result))
        print(part, call, '=>', re.sub(r'Objects/\w+\.c:\d+: ', '', result))
