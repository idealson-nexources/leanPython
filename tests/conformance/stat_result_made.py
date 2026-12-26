import os, pickle, time
t = (33188, 131078, 64769, 1, 1000, 5000, 12288, 1323629595, 1324180496, 1324180497)
for a in (t,), (t + (1.5, 2.5),), (t, {"st_mtime": 7}), (t + (1.5,), {"st_ctime": 3.5, "st_mtime_ns": 9, "nothing": 1}), (t + tuple(range(9)),):
    s = os.stat_result(*a); print(s); print(s.st_atime, s.st_mtime, s.st_ctime, s.st_mtime_ns, s.st_blksize, s[7:], len(s))
    p = pickle.loads(pickle.dumps(s)); print(p == s, p.st_mtime, p.st_ctime)
for a in t[:9], t + tuple(range(10)):
    try: os.stat_result(a)
    except TypeError as e: print(e)
s = os.stat("/"); print(repr(s).count("?"), [f.split("=")[0] for f in repr(s)[15:-1].split(", ")], type(s.st_mtime), type(s[8]))
print(os.stat_result.__match_args__, os.stat_result.n_fields, os.stat_result.n_unnamed_fields)
u = time.gmtime(0); print(u, u.tm_zone, time.struct_time(tuple(u)[:9]).tm_zone)
