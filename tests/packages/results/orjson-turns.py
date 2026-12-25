# orj.py WAY: test_memory_loads_keys (100 loads of 1024 keys) and test_memory_dumps_exc (10,000 errors) of orjson 3.13.0, the same turn 40 times. KB, resident; the test allows 4096 for the first turn
import gc, orjson, sys
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
class U: pass
way = sys.argv[1]; val = orjson.dumps({f"key_{i}": "value" for i in range(1024)}); d = U(); assert orjson.loads(val)
if way != "keys": gc.disable()
def turn():
    if way == "keys":
        for _ in range(100): x = orjson.loads(val); assert x
        gc.collect()
    else:
        for _ in range(10000):
            try: orjson.dumps(d)
            except orjson.JSONEncodeError: pass
gc.collect(); m = [rss()]
for _ in range(40): turn(); m.append(rss())
print(way, "first turn +", m[1] - m[0], "| then", [x - m[1] for x in m[2:12]], "| from turn 20 to 40:", m[40] - m[20])
