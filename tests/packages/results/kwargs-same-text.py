import sys
class K(str):
    def __hash__(self): return 12345
def call():
    return dict(**{"a": 1, K("a"): 2})
def t():
    try: r = call(); return len(r), [type(k).__name__ for k in r]
    except TypeError as e: return "TypeError: " + str(e)
print(t())
sys.settrace(lambda *a: None)
print(t())
