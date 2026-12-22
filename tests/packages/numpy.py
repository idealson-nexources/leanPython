import io

import numpy as np

a = np.arange(6.0).reshape(2, 3)
assert (a @ a.T).tolist() == [[5.0, 14.0], [14.0, 50.0]]
assert a[:, 1:].sum(axis=0).tolist() == [5.0, 7.0]
assert np.allclose(np.linalg.solve([[2.0, 1], [1, 3]], [3.0, 5]), [0.8, 1.4])
assert (a > 2).nonzero()[1].tolist() == [0, 1, 2]
r = np.zeros(2, dtype=[("x", "i4"), ("name", "U5")])
r[0] = (3, "abc")
assert r["x"].tolist() == [3, 0] and r[0]["name"] == "abc"
f = io.BytesIO()
np.save(f, a)
f.seek(0)
assert np.array_equal(np.load(f), a)
assert np.random.default_rng(1).integers(0, 10, 5).shape == (5,)
assert bytes(memoryview(np.array([1, 2], dtype="u1"))) == b"\1\2"
print("ok numpy")
