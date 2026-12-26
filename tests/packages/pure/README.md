# The own tests of packages in pure Python

What CPython's suite does not show, the suites of packages do. Each test is run with CPython 3.12.16 and with LeanPython, and the outcomes are compared one by one.

    export PURE=<an empty directory>
    mkdir -p $PURE/{sd,res,bin}; cp .lake/build/bin/leanPython $PURE/bin/
    <CPython 3.12.16> -m venv $PURE/c; $PURE/bin/leanPython -m venv $PURE/l     # then pip install the same packages, with what their tests need, in both
    python3 -I get.py jinja2 parso …          # source archives of PyPI, by sha256, in $PURE/src
    python3 run.py c 3 [package …]            # with CPython: $PURE/res/PACKAGE.c.json and .txt; T= limit of time in seconds
    python3 run.py l 3 [package …]            # with LeanPython
    python3 compare.py [package …]

Differences that are none: names of tests with a date or a path in them; `werkzeug` `test_exclude_patterns`, since the prefix of LeanPython is `$PURE` itself;
`wrapt` `test_import_deadlock_3`, which fails alone with CPython too. Known and left: `is` between equal texts (`jinja2` 4, `wrapt` 3), the order of lone surrogates (`pyyaml` 2).
