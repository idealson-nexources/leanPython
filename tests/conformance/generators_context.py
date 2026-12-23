# The __context__ of what is thrown into a generator: what the generator handles, not what its caller does.
def g():
    try: yield 1
    except ValueError as e: yield repr(e.__context__)
def n():
    try: raise KeyError
    except KeyError:
        try: yield 1
        except ValueError as e: yield repr(e.__context__)
for f in g,n:
    i=f(); next(i); print(i.throw(ValueError()))
    try: raise OSError
    except OSError:
        i=f(); next(i); print(i.throw(ValueError()))
        i=f(); next(i); 
        try: i.throw(TypeError())
        except TypeError as e: print(repr(e.__context__))
    i=f(); next(i)
    try: raise OSError
    except OSError as o:
        e=ValueError(); e.__context__=o; print(i.throw(e))


class It:
    def __iter__(s): return s
    def __next__(s): return 1
class Th(It):
    def throw(s,*a): raise KeyError('from throw')
class Th2(It):
    def throw(s,*a): raise a[0]
def sub():
    try: yield 1
    except ValueError as e: raise IndexError('i')
def sub2():
    yield 1
def outer(x):
    try: yield 0
    except GeneratorExit:
        try: yield from x
        except BaseException as e:
            r=[]
            while e: r.append(type(e).__name__); e=e.__context__
            yield r
def plain(x):
    yield 0
    try: yield from x
    except BaseException as e:
        r=[]
        while e: r.append(type(e).__name__); e=e.__context__
        yield r
for f in outer, plain:
    for m in It,Th,Th2,sub,sub2:
        for x in ValueError('v'),KeyError('k'):
            g=f(m()); next(g)
            if f is outer: g.throw(GeneratorExit())
            else: next(g)
            print(f.__name__,m.__name__,g.throw(x))
            try: raise OSError
            except OSError:
                g=f(m()); next(g)
                if f is outer: g.throw(GeneratorExit())
                else: next(g)
                print('  in except',g.throw(type(x)()))
