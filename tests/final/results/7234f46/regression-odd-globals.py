class D(dict):
    def __missing__(self, key): return key
exec("1", D())
class A: type B = int
print(A.B.__value__)
