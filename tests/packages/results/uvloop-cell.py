import gc, logging, uvloop
# 69fc463: SIGSEGV in Capi.settleCells at a gc.collect(). A cell holds an object of C (uvloop's Handle) that dies in the same cycle. Needed: the error in z, loop.close(), and that the cell holds the handle.
logging.getLogger("asyncio").disabled = True
def f():
    kept = None
    class Loop(uvloop.Loop):
        def default_exception_handler(self, context):
            nonlocal kept
            kept = context["handle"]
    loop = Loop()
    def z(): loop.stop(); 1 / 0
    loop.call_soon(z); loop.run_forever(); loop.close()
for i in range(30): f(); gc.collect()
print("ok")
