# the module's own code reads its `__spec__`
from spec_pkg import a
print(sorted(a.names), __spec__)
