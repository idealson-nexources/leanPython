# What runs this program, and where its modules come from.
import json, sys, os, platform, sysconfig
import _json, ctypes
def images():
    if sys.platform != "darwin":
        with open("/proc/self/maps") as f: return sorted({l.split()[-1] for l in f if "/" in l})
    d = ctypes.CDLL(None); d._dyld_get_image_name.restype = ctypes.c_char_p
    return [d._dyld_get_image_name(i).decode() for i in range(d._dyld_image_count())]
im = images()
print(json.dumps({"version": sys.version, "implementation": sys.implementation.name, "cache_tag": sys.implementation.cache_tag,
  "executable": sys.executable, "prefix": sys.prefix, "base_prefix": sys.base_prefix, "path": sys.path, "flags": str(sys.flags),
  "platform": platform.platform(), "machine": platform.machine(), "soabi": sysconfig.get_config_var("SOABI"),
  "json": __import__("json").__file__, "_json": getattr(_json, "__file__", None),
  "program": im[0] if sys.platform == "darwin" else os.readlink("/proc/self/exe"),
  "libpython_loaded": [i for i in im if "ython" in os.path.basename(i)],
  "outside_system": [i for i in im if not i.startswith(("/usr/lib/", "/System/"))]}, indent=1))
