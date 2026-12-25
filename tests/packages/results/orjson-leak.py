# orjson.loads of the same text, 12,000 times: the memory must not grow. For each kind of value: MB before, and after each fourth.
import gc, sys, orjson
N = 3000
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1]) // 1024
kinds = {"numbers": "[1, 2.5, null, true]", "short text": '["abc"]', "long text": '["' + "x" * 200 + '"]', "text not ASCII": '["' + "é" * 100 + '"]', "text in UCS2": '["' + "€" * 100 + '"]',
         "empty dict": "{}", "dict": '{"k": 1}', "ten names": "{" + ", ".join(f'"k{i}": 1' for i in range(10)) + "}", "long name": '{"' + "k" * 80 + '": 1}', "nested lists": "[[[[]]]]", "list of 100": str([1] * 100), "dict in dict": '{"a": {"b": 1}}',
         "200 names": "{" + ", ".join(f'"{i}": 1' for i in range(200)) + "}", "30 names": "{" + ", ".join(f'"{i}": 1' for i in range(30)) + "}", "50 dicts": "[" + ", ".join('{"v": 1}' for i in range(50)) + "]",
         "50 texts": "[" + ", ".join(f'"t{i}"' for i in range(50)) + "]"}
for name in sys.argv[1:] or kinds:
    text = kinds[name].encode(); out = [rss()]
    for _ in range(4):
        for _ in range(N): orjson.loads(text)
        gc.collect(); out.append(rss())
    print(name, out)
