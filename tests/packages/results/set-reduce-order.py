import copy, pickle
# set.__reduce__ of a subclass takes the elements from its own __iter__, in its order (sqlalchemy.util.OrderedSet)
class S(set):
    def __iter__(self): return iter(sorted(set(set.__iter__(self)), reverse=True))
class F(frozenset):
    def __iter__(self): return iter(sorted(frozenset.__iter__(self), reverse=True))
for c in S, F: print(c([2, 4, 9, 42]).__reduce__()[1])
