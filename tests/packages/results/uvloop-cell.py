import gc, sys, uvloop, logging
logging.getLogger("asyncio").disabled = True
def f():
    ctx = None
    class Loop(uvloop.Loop):
        def default_exception_handler(self, context):
            nonlocal ctx
            ctx = context
            raise ValueError("spam")
    loop = Loop()
    def z(): loop.stop(); 1 / 0
    for _ in range(2): loop.call_soon(z); loop.run_forever()
    r = type(ctx); loop.close(); return r
for i in range(30): f(); gc.collect()
print("ok")
