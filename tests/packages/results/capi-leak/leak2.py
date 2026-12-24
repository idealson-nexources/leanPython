import sys; sys.path.insert(0, sys.argv[1]); import gc, leak2
names="join repr call_list setattr_list D(D(float)) D(D(str)) D(float) AsTuple str len call_dict iter slice set_in_dict dict_copy sort D(L)_freed_in_C method_append dict_update err_list err_dict pack_list compare seq_tuple getitem".split()
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
class O: pass
o=O()
for m,n in enumerate(names):
    f = o if m==3 else (lambda x: None)
    def w(k):
        for _ in range(k):
            try: leak2.run(m, f)
            except ValueError: pass
    w(5000); gc.collect(); a=rss(); w(40000); gc.collect(); b=rss(); w(40000); gc.collect(); c=rss()
    if min(b-a,c-b)*1024//40000>12: print(n, (b-a)*1024//40000, (c-b)*1024//40000)
print("done")
