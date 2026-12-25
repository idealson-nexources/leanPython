# On a machine without Tcl (or gdbm, for the second): an import must raise ImportError, before and after importlib is loaded.
def t(n):
    try: __import__(n); return "imported"
    except Exception as e: return f"{type(e).__name__}: {e}"
print(t("tkinter"), "|", t("_gdbm"))
import importlib.util
print(t("tkinter"), "|", t("_gdbm"))
