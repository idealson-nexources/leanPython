"""Does a thread that does not have the turn (the GIL) leave the objects of Lean alone?

    python3 tests/turns.py [directory of the C code that Lean made]

Counts are changed without a lock: a thread that takes, drops, makes or frees an object while another one runs leaves a wrong count, or a heap that the
collector cannot read (docs/runtime.md). The turn is given and taken back in C, around the one call that lasts, and `Ffi.blocking` takes the name of a
function and its arguments, not something to do. That leaves two ways to go wrong, looked for here:
1. giving the turn, taking it, or making a thread somewhere else: the functions that may are named below, with the reason;
2. in one of them, or in a function that C calls (`withTurn`, the C API), an object that the compiler counts or frees before the turn is taken or after it
   is given. The C code tells: `.lake/build/ir`, or the directory named. Without it only 1 is done.
"""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
vm = root / "LeanPython" / "VM"

# What gives or takes the turn, or runs something beside it.
WORDS = r"\b(gilPrim|gilOp|lp_turn|giveTurn|gilRelease|gilAcquire|takeTurn|callOut|outPrim|enterTurn|leaveTurn|newThread|spawnPrim|pthread_create|asTask|mapTask|bindTask|IO\.wait|Promise)\b"
ALLOWED = {
    "Ffi.lean": {
        "gilPrim": "the turn itself", "gilOp": "", "outPrim": "gives it around one call", "callOut": "", "blocking": "", "enterTurn": "for C code that calls us", "leaveTurn": "", "withTurn": "",
    },
    "Lib/Thread.lean": {
        "gilShare": "only sets the time", "gilSetup": "makes it", "takeTurn": "", "giveTurn": "", "gilRelease": "", "gilAcquire": "",
        "stopHere": "the end of a thread that outlives the program", "yieldTurn": "gives it and has it back in C", "waitLock": "the same", "wakeLock": "only says that a lock is free", "freeLock": "the same", "lockWait": "only says that a wait begins",
        "threadMainPrim": "takes it first and gives it last", "spawnPrim": "waits, in its turn, until the new thread has said its number", "newThread": "", "startThread": "",
    },
    "Capi/State.lean": {
        "release": "for C code that gives it", "acquire": "", "newcomer": "", "gilStateRelease": "", "threadStateDeleteCurrent": "", "createInterp": "", "endInterpreter": "",
        "anyhow": "for what C may ask without it", "leaveWith": "", "createPrim": "a thread of C alone", "threadStart": "",
    },
    "Lib/Fault.lean": {
        "watchPrim": "a thread of C, which takes the turn to report, or does without if it is not given", "init": "a fatal error in another thread, while this one waits for the end",
    },
    "Lib/Sqlite.lean": {"runOut": "a loop in C", "createFn": "ten arguments"},
    "Lib/Hashes.lean": {"scrypt": "ten arguments"},
    "Lib/Ctypes.lean": {"callPointer": "sets errno, and may call without giving the turn"},
}
wrong = []

HEAD = re.compile(r"^(?:@\[.*?\] *)*(?:(?:private|protected|partial|noncomputable|unsafe) +)*(def|opaque|initialize|abbrev|instance|theorem|structure|inductive)\b *([\w.'?!]*)")
for path in sorted(vm.rglob("*.lean")):
    name = str(path.relative_to(vm))
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), path.read_text(), flags=re.S)
    inside, start = "", 0
    lines = text.split("\n")
    for number, line in enumerate(lines, 1):
        line = re.sub(r"(^|\s)--.*", "", line)
        if line.startswith("@["):
            # the attribute may hold the C code, over several lines: it belongs to what follows
            for later in lines[number - 1:]:
                if m := HEAD.match(re.sub(r'^.*"\] *', "", later)):
                    inside = m[2]
                    break
        elif m := HEAD.match(line):
            inside = m[2]
        for word in re.findall(WORDS, line):
            if inside in ALLOWED.get(name, {}):
                continue
            wrong.append(f"LeanPython/VM/{name}:{number}: {word} in {inside}: may it? Then name it in tests/turns.py, with the reason")

# ---------------------------------------------------------------- the C code
where = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else root / ".lake" / "build" / "ir" / "LeanPython" / "VM"
TAKE = re.compile(r"_(enterTurn|gilAcquire|takeTurn)\(")
GIVE = re.compile(r"_(leaveTurn|leaveWith|gilRelease|giveTurn)\(")
TOUCH = re.compile(r"\blean_(?!object\b|unbox|is_scalar|obj_tag|box\(|usize|uint|io_result|bool)\w+|m_value|\bl_\w+\(")
seen = 0
for path in sorted(where.rglob("*.c")) if where.is_dir() else []:
    text = path.read_text()
    if not TAKE.search(text) and not GIVE.search(text) and path.name != "State.c":
        continue
    starts = [m.start() for m in re.finditer(r"^(?:LEAN_EXPORT|static) .*\{$", text, re.M)]
    for a, b in zip(starts, [*starts[1:], len(text)]):
        name, *rows = text[a:b].split("\n")
        name = name.partition("(")[0].split()[-1]
        if name.endswith("leaveWith___boxed"):
            # made in case the function is used as a value, which it is not
            continue
        takes = [i for i, r in enumerate(rows) if TAKE.search(r) and "extern" not in r]
        gives = [i for i, r in enumerate(rows) if GIVE.search(r) and "extern" not in r]
        if path.name == "State.c" and (direct := [i for i, r in enumerate(rows) if "lp_turn(" in r and "extern" not in r]):
            if name.endswith("leaveWith"):
                gives = direct
            else:
                takes, gives = direct[:1], gives + direct[1:]
        if not takes and not gives:
            continue
        seen += 1
        if takes and ("_enterTurn(" in rows[takes[0]] or "lp_turn(" in rows[takes[0]]):
            for r in rows[:takes[0]]:
                if m := TOUCH.search(r):
                    wrong.append(f"{path.name}: {name}: before the turn is taken: {r.strip()[:150]}")
        for i in gives:
            # up to the end of the function, or of this branch
            for r in rows[i + 1:]:
                if m := TOUCH.search(r):
                    wrong.append(f"{path.name}: {name}: after the turn is given: {r.strip()[:150]}")
                if re.match(r"\s*(return|goto)\b", r):
                    break
if wrong:
    print("\n".join(wrong))
elif len(sys.argv) > 1:
    print(f"{seen} functions of the C code looked at")
sys.exit(bool(wrong))
