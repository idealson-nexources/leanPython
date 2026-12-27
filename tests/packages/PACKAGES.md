# Widely used packages of PyPI

133 of 133 packages install and work with LeanPython (commit `7234f46`, Linux x86-64). Each one: a new virtual environment, `pip install NAME`, then one short program that uses it. It works when the output and the exit status are those of CPython 3.12.13 with the same version of the package; addresses and paths are left out of the comparison, and warnings are turned off (`-W ignore`).

`many.py` and the programs of `many.txt`, in this folder, repeat the check. The list is ours, not a measured ranking. One use is not a test suite: the last column says how the package's own suite ended, where it was run, on the same commit; `results/differences.md` has the cause of each difference. An empty cell means that it was not run.

"Native code" means that the package, or one that it needs, has compiled modules. They come from PyPI's wheels, made for CPython.

**Known not to work**: `numba` (0.68.1). A function that it has compiled works at its first call and ends the process with a segmentation fault at the second. The two causes are in the interpreter: see "Known faults" in the README.

**More memory than CPython when objects hold themselves** (commit `7234f46`). Such cycles are only freed by the collector, which runs here after 200,000 objects or more, or when the process has more than twice what it had
after the last collection, and 256 MB; this is looked at every 1024 objects. CPython runs it after 700 objects. Nothing is lost for good, but the most that a program takes differs: 20,000 cycles of 10 KB, 269 MB (CPython 20);
of 100 KB, 370 to 438 MB (86); of 1 MB, 367 to 435 MB (782); 2,000 of 10 MB, 431 to 1,290 MB (CPython, stopped by the test at 6 GB). A threaded server of which each request leaves a cycle of 10 KB: 124 to 464 MB (22 to 28).
`gc.collect()` from time to time brings it down. Programs: `results/cycles-by-thread.py`, `results/big-cycles.py`. Under gevent and greenlet the
collector could wait without end up to `7234f46` (1,185 MB after 100,000 such requests); with `d8b80c6` it runs there too: at most 542 MB (CPython 36).

**A test of greenlet that passes by chance**: `test_untracked_memory_doesnt_increase_unfinished_thread_dealloc_in_main`. On `e281e6d`, each pass in its own process: at rest 62 of 100 fail, with a loaded
processor 65 of 83; CPython 3.12.13 none of 100 and none of 100. The test makes 20,000 greenlets that wait, at most 100 times, in threads that end, and drops them after; it stops as soon as one reading of the memory is not above the
highest seen before. CPython is there after 3 to 9 times. Here each greenlet keeps about 0.6 KB for ever: those passes that succeed do so at the 80th or the 100th time, by a reading that goes down a little, with more than 1 GB.
**Why**: the thread is over, so greenlet cannot throw `GreenletExit` into them, and throws their C stacks away. In CPython the variables of a function live apart, in the thread's `datastack`, which greenlet gives back. Here the
function that runs holds its `Frame` from the C stack: that one reference is lost with it, and with the frame its variables, their dictionary and the sleeping block that C had (176 bytes of the 0.6 KB).
**What a program sees**: memory only. In CPython too, what such greenlets hold is never ended and their `finally` never run (`greenlet.py` checks it), and memory is lost but for the smallest functions: one that calls another, 161 bytes in CPython
and 1,085 here; nine calls deep, 1,603 and 2,753 (`results/greenlet-abandoned.py`). Greenlets dropped while their thread lives, or by it, keep nothing. **Why it stays**: to free the frame in spite of its count may leave
another thread or a traceback with a freed object; to empty it would run finalizers that CPython does not run, and would still leave some memory, where the test accepts none. Program: `results/greenlet-dead-thread.py`.

| Package | Installs | Works | Its own tests |
|---|---|---|---|
| boto3 | yes, 1.45.8, Python only | yes |  |
| botocore | yes, 1.45.8, Python only | yes |  |
| urllib3 | yes, 2.8.1, Python only | yes |  |
| requests | yes, 2.34.2, native code | yes |  |
| certifi | yes, 2026.11.20, Python only | yes |  |
| typing-extensions | yes, 4.16.0, Python only | yes |  |
| charset-normalizer | yes, 3.5.3, native code | yes |  |
| idna | yes, 3.22, Python only | yes |  |
| setuptools | yes, 84.2.1, Python only | yes |  |
| packaging | yes, 26.4, Python only | yes |  |
| six | yes, 1.17.0, Python only | yes |  |
| python-dateutil | yes, 4.0.0, Python only | yes |  |
| numpy | yes, 2.5.5, native code | yes | 48,157 pass (CPython 48,158 on the same machine), 1 fails of our own |
| pyyaml | yes, 6.0.5, native code | yes |  |
| s3transfer | yes, 0.19.5, Python only | yes |  |
| click | yes, 8.5.1, Python only | yes |  |
| cryptography | yes, 51.0.1, native code | yes | 4627 pass, as with CPython |
| cffi | yes, 2.1.1, native code | yes | 1958 pass, 103 skipped, none fails |
| pycparser | yes, 3.12, Python only | yes |  |
| pydantic | yes, 2.14.4, native code | yes |  |
| pydantic-core | yes, 2.50.5, native code | yes |  |
| annotated-types | yes, 0.8.0, Python only | yes |  |
| typing-inspection | yes, 0.4.5, Python only | yes |  |
| attrs | yes, 26.1.0, Python only | yes |  |
| fsspec | yes, 2026.9.0, Python only | yes |  |
| s3fs | yes, 2026.9.0, native code | yes |  |
| aiobotocore | yes, 3.10.0, native code | yes |  |
| aiohttp | yes, 3.14.5, native code | yes |  |
| frozenlist | yes, 1.8.0, native code | yes |  |
| multidict | yes, 7.3.0, native code | yes | 4828 pass, 196 skipped, 5 fail that pass with CPython (4: names of keyword arguments; 1: count of references) |
| yarl | yes, 1.25.1, native code | yes |  |
| propcache | yes, 0.5.4, native code | yes |  |
| aiosignal | yes, 1.4.0, native code | yes |  |
| aiohappyeyeballs | yes, 2.7.1, Python only | yes |  |
| wrapt | yes, 2.5.2, native code | yes |  |
| greenlet | yes, 3.5.6, native code | yes | 172 run, 2 fail: the main greenlet of a finished thread is kept; greenlets dropped after their thread keep memory (see above) |
| sqlalchemy | yes, 2.1.10, native code | yes |  |
| pandas | yes, 3.1.2, native code | yes | 414 of 417 files give CPython's counts, 75,231 tests pass; 7 fail that pass with CPython: they want two NaNs made apart to differ for `is` |
| pytz | yes, 2026.6, Python only | yes |  |
| tzdata | yes, 2026.6, Python only | yes |  |
| grpcio | yes, 1.86.1, native code | yes |  |
| protobuf | yes, 7.37.1, native code | yes |  |
| googleapis-common-protos | yes, 1.76.0, native code | yes |  |
| google-auth | yes, 2.63.7, native code | yes |  |
| google-api-core | yes, 2.46.2, native code | yes |  |
| rsa | yes, 4.9.1, Python only | yes |  |
| pyasn1 | yes, 0.6.5, Python only | yes |  |
| pyasn1-modules | yes, 0.4.2, Python only | yes |  |
| cachetools | yes, 8.0.5, Python only | yes |  |
| jmespath | yes, 1.1.0, Python only | yes |  |
| jinja2 | yes, 3.1.6, native code | yes |  |
| markupsafe | yes, 3.0.4, native code | yes | all pass |
| werkzeug | yes, 3.1.9, native code | yes |  |
| flask | yes, 3.1.3, native code | yes |  |
| itsdangerous | yes, 2.2.0, Python only | yes |  |
| blinker | yes, 1.9.0, Python only | yes |  |
| filelock | yes, 4.7.0, Python only | yes |  |
| platformdirs | yes, 4.16.0, Python only | yes |  |
| virtualenv | yes, 21.19.0, Python only | yes |  |
| distlib | yes, 0.4.5, Python only | yes |  |
| pluggy | yes, 1.7.0, Python only | yes |  |
| iniconfig | yes, 2.3.1, Python only | yes |  |
| pytest | yes, 9.2.0, Python only | yes |  |
| tomli | yes, 2.5.0, native code | yes |  |
| tomlkit | yes, 0.15.3, Python only | yes |  |
| colorama | yes, 0.4.6, Python only | yes |  |
| pygments | yes, 2.21.1, Python only | yes |  |
| rich | yes, 15.0.0, Python only | yes |  |
| markdown-it-py | yes, 4.4.0, Python only | yes |  |
| mdurl | yes, 0.1.2, Python only | yes |  |
| psutil | yes, 7.2.2, native code | yes |  |
| rpds-py | yes, 2026.12.2, native code | yes |  |
| referencing | yes, 0.37.0, native code | yes |  |
| jsonschema | yes, 4.26.0, native code | yes |  |
| jsonschema-specifications | yes, 2025.9.1, native code | yes |  |
| lxml | yes, 6.2.1, native code | yes | all 2036 pass |
| beautifulsoup4 | yes, 4.15.0, Python only | yes |  |
| soupsieve | yes, 4.1.6, Python only | yes; installed together with `beautifulsoup4`: it cannot be imported without it, with CPython neither |  |
| pillow | yes, 13.0.0, native code | yes | 5583 pass, 141 skipped, none fails, as with CPython |
| scipy | yes, 1.18.1, native code | yes |  |
| scikit-learn | yes, 1.10.0, native code | yes |  |
| joblib | yes, 1.6.0, Python only | yes |  |
| threadpoolctl | yes, 3.8.0, Python only | yes |  |
| msgpack | yes, 1.2.4, native code | yes |  |
| coverage | yes, 7.18.0, native code | yes |  |
| bcrypt | yes, 5.1.0, native code | yes |  |
| pynacl | yes, 1.6.2, native code | yes |  |
| paramiko | yes, 5.1.0, native code | yes |  |
| pyjwt | yes, 2.15.1, Python only | yes |  |
| oauthlib | yes, 4.0.1, Python only | yes |  |
| requests-oauthlib | yes, 2.0.0, native code | yes |  |
| websockets | yes, 17.4, native code | yes |  |
| orjson | yes, 3.13.0, native code | yes |  |
| regex | yes, 2026.12.23, native code | yes |  |
| tqdm | yes, 4.70.2, Python only | yes |  |
| anyio | yes, 4.16.0, Python only | yes |  |
| sniffio | yes, 1.3.1, Python only | yes |  |
| h11 | yes, 0.16.0, Python only | yes |  |
| httpcore | yes, 1.0.9, Python only | yes |  |
| httpx | yes, 0.29.0, Python only | yes |  |
| starlette | yes, 1.11.2, Python only | yes |  |
| fastapi | yes, 0.168.4, native code | yes |  |
| uvicorn | yes, 0.58.0, Python only | yes |  |
| docutils | yes, 0.23.2, Python only | yes |  |
| pyparsing | yes, 3.3.4, Python only | yes |  |
| pyopenssl | yes, 26.5.1, native code | yes |  |
| isodate | yes, 0.7.2, Python only | yes |  |
| azure-core | yes, 1.41.0, native code | yes |  |
| msal | yes, 1.40.0, native code | yes |  |
| zipp | yes, 4.1.2, Python only | yes |  |
| importlib-metadata | yes, 10.2.0, Python only | yes |  |
| opentelemetry-api | yes, 1.46.2, Python only | yes |  |
| opentelemetry-sdk | yes, 1.46.2, Python only | yes |  |
| pyarrow | yes, 27.0.0, native code | yes |  |
| matplotlib | yes, 3.11.2, native code | yes |  |
| psycopg2-binary | yes, 2.9.13, native code | yes | 748 of 749 pass, as with CPython (run with `psycopg2`, the same code) |
| zstandard | yes, 0.26.0, native code | yes |  |
| google-crc32c | yes, 1.9.1, native code | yes |  |
| tiktoken | yes, 0.14.0, native code | yes |  |
| tokenizers | yes, 1.0.1, native code | yes |  |
| openai | yes, 3.76.1, native code | yes |  |
| jiter | yes, 0.21.0, native code | yes |  |
| networkx | yes, 3.7, Python only | yes |  |
| sympy | yes, 1.14.0, Python only | yes |  |
| mypy | yes, 2.5.0, native code | yes |  |
| ruff | yes, 0.17.8, native code | yes |  |
| black | yes, 26.12.0, native code | yes |  |
| uvloop | yes, 0.24.0, native code | yes |  |
| ujson | yes, 6.1.0, native code | yes |  |
| gevent | yes, 26.9.0, native code | yes | 2174 run, 1 fails that passes with CPython: slower than its limit of 0.2 s |
| sortedcontainers | yes, 2.4.0, Python only | yes |  |
| tenacity | yes, 9.2.1, Python only | yes |  |
| tabulate | yes, 0.10.0, Python only | yes |  |
