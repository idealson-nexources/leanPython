"""What depends on `setlocale`, compared with CPython on locales made for the occasion by `localedef` (package `locales`).

    python3 tests/locales.py .lake/build/bin/leanPython python3.12
"""
import os
import pathlib
import subprocess
import sys
import tempfile

UTF8 = "en_US fr_FR de_DE ja_JP he_IL br_FR ar_AE my_MM eu_ES or_IN fa_IR tr_TR en_IN es_MX uk_UA de_CH hu_HU".split()
LATIN = "en_US fr_FR de_DE br_FR".split()


def show():
    import decimal
    import locale
    import time
    import _locale
    when = (2024, 5, 6, 17, 8, 9, 0, 127, 0)
    items = sorted((v, k) for k, v in vars(_locale).items() if type(v) is int and not k.startswith(("LC_", "CHAR")))
    names = sorted(os.listdir(os.environ["LOCPATH"])) + ["C", "C.UTF-8", "xx_YY"]
    numbers = [(x, s) for x in (0, 5, 1234567, -12345678901234, 1234567.5, -0.5, 1e300, float("inf"), float("nan"), 1234.5 - 12345.25j, True,
                                decimal.Decimal("1234567.891")) for s in ("n", "20n", "020n", "015n", "+n", " n", "*^30n", "=+18n", ".3n", ".10n", "#n")]
    shows = [lambda: sorted(locale.localeconv().items())]
    shows += [lambda k=k, v=v: (k, _locale.nl_langinfo(v)) for v, k in items]
    shows += [lambda f=f: (f, time.strftime(f, when)) for f in ("%a %A %b %B %c %x %X %p %r %Z", "%Ec %EC %Ex %EX %Ey %EY", "%Od %Oe %OH %OI %Om %OM %OS %OU %Ow %Oy", "é%A")]
    shows += [lambda x=x, s=s: (x, s, format(x, s)) for x, s in numbers]
    shows += [lambda: locale.format_string("%.2f", 1234567.891, grouping=True), lambda: locale.currency(1234567.891, grouping=True),
              lambda: locale.strcoll("a", "é") < 0, lambda: locale.strxfrm("é") < locale.strxfrm("f"), locale.getencoding, locale.getlocale,
              lambda: locale.atof("1.234,5"), lambda: open(os.devnull).encoding, lambda: open(os.devnull, encoding="locale").encoding, lambda: "É".lower()]
    for ctype in (None, "C.UTF-8", "C", "fr_FR.ISO8859-1"):
        for name in names:
            locale.setlocale(locale.LC_ALL, "C")
            try:
                print("==", ctype, name, locale.setlocale(locale.LC_ALL, name))
            except locale.Error as e:
                print(name, e)
                continue
            if ctype:
                locale.setlocale(locale.LC_CTYPE, ctype)
            for f in shows:
                try:
                    print(ascii(f()))
                except Exception as e:
                    print(type(e).__name__, ascii(str(e)))


def main(ours, cpython):
    with tempfile.TemporaryDirectory() as d:
        where = pathlib.Path(d, "locales")
        where.mkdir()
        for codec, suffix, names in ("UTF-8", "UTF-8", UTF8), ("ISO-8859-1", "ISO8859-1", LATIN):
            for n in names:
                subprocess.run(["localedef", "--no-archive", "-c", "-i", n, "-f", codec, where / f"{n}.{suffix}"], stderr=subprocess.DEVNULL)
        made = len(list(where.iterdir()))
        env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LC_"))} | {"LOCPATH": str(where), "LANG": "C.UTF-8"}
        outs = [subprocess.run([exe, __file__, "show"], env=env, capture_output=True, text=True) for exe in (ours, cpython)]
    lines = [p.stdout.splitlines() for p in outs]
    part = bad = 0
    for a, b in zip(*lines):
        if b.startswith("=="):
            part = b
        if a != b:
            bad += 1
            if bad <= 20:
                print(part, "\n  ours   ", a, "\n  CPython", b)
    print(f"{made} locales, {len(lines[1])} lines, {bad + abs(len(lines[0]) - len(lines[1]))} differences", outs[0].stderr[-500:], outs[1].stderr[-500:])
    return bool(bad or len(lines[0]) != len(lines[1]) or not made or len(lines[1]) < 1000)


if __name__ == "__main__":
    if sys.argv[1:] == ["show"]:
        show()
    else:
        sys.exit(main(*sys.argv[1:]))
