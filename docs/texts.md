# Texts, surrogates and private characters

A text of Python is a list of code points, U+0000 to U+10FFFF, of which some may be surrogates (U+D800 to U+DFFF) that stand alone. A `String` of Lean is made of characters, which exclude surrogates. `VM/Points.lean` says how the first is written as the second:

| code point | written as |
| --- | --- |
| U+D800 to U+DFFF | one character, U+10F000 to U+10F7FF |
| U+10F000 to U+10F800, when the program really has it | two: U+10F800 (`escC`, the mark), then itself |
| any other | itself |

**Proved** there, of the functions that run: reading what was spelled gives it back (`points_spell`); two texts spelled alike are the same (`spell_inj`); the spelling of `a + b` is that of `a`, then that of `b` (`spell_append`). So equality, hashing, keys of dicts, names of attributes, joining, and searches of a text without marks know nothing of all this.

Also proved, in `VM/Fast.lean`, of what asks C for a byte before it looks further (`mayHaveSurr`, the byte F4): `hasSurr` and `hasEsc` answer what the whole search would, `lenP` is the number of code points, `ofRaw` spells the text, `ltP` is the order of the lists of code points. Believed for this: `hasBytePrim`, that C says whether a byte is in the UTF-8 of a text (`Ref.hasByte`); `hasChar` stands on it too.

What *counts* characters does: a character with a mark takes two places in the `String`. Such a text is a value of its own.

- `Value.str s`: no mark in `s`. One character of the `String` is one code point; everything that was written and proved for texts holds.
- `Value.wide s`: `s` has a mark.
- `mkText s` chooses, and is the only way to make a value from a `String` that may have a mark (`mkText_inj`: one value for each text). A text that loses its last such character is a `.str` again, whatever the operation.

U+10F000 to U+10F800 is the end but one of the last private plane. Until 27 December 2026 surrogates stood at U+F1800 to U+F1FFF, and a program that used these characters got surrogates: `chr(0xF1800) == "\ud800"`.

## Rules

- A pattern that takes a text is `| .str s | .wide s`, or `v.text?`, `v.isText`. `python3 tests/texts.py` refuses `.str` alone, unless the line says why (`-- one form: why`).
- Count with `lenP`, go through code points with `points` (`units`: one text for each), build with `pushN`, `strN`, `spell`. `ordC` and `chrN` are for one character of a `.str`.
- Order: `ltP`, by code points. A surrogate is below U+E000, though its character is above.
- Bytes that become a text go through `ofRaw`: UTF-8 can hold U+10F000. The bytes of a text are `encUtf8 s "strict"`, which refuses surrogates as CPython does; `s.toUTF8` only when `s` is ASCII, or for hashes and comparisons.
- **Source code** is a `String` as it was read, without marks (`rawOf`): it has no surrogates. Constants and names go through `ofRaw` or `pushN` when they leave the tokenizer. The key of compiled code holds the version of `Points.lean`, so that files of an older spelling are not read.
- A method of `str` on a `.wide` works on another spelling (`swapped`, `Ops.lean`): the reserved characters are replaced by a block of private characters that no operand uses, the method runs on texts without marks, and the block is put back in the result, or in the arguments of the error. The methods named in `pointwise` need no such thing. If the operands use all 29 blocks, `NotImplementedError`.
- The C API sees code points: `strShape` (`Capi/Core.lean`) gives length and kind, the blocks are written and read by code points.

## Checks

`tests/random_texts/compare.py CPYTHON LEANPYTHON 1 20`: 4,000 calls for each seed, of about 250 operations (methods of `str`, codecs, `format`, `re`, `json`, `pickle`, `marshal`, `io`, `csv`, `sqlite3`, `xml`, `tokenize`, `ctypes`, names of classes and attributes…), on texts with surrogates, with the characters of the block and with its neighbours. `tests/capi/points.c`: the same for C. `tests/conformance/private_plane.py` and `private_names.py`. `LeanPythonTest/Texts.lean`: the search done in C for a byte, each of the 256.

## What remains

- `__slots__` takes any name of characters above U+007F, where CPython asks for an identifier (older than this).
- `hashlib.new("\0")` raises `ValueError` where CPython raises `TypeError` (found by the random calls; nothing to do with surrogates).

Cost, both without profile, against `0284a2d`: 1.0017 times the instructions, mean of the 64 programs. f-strings 1.017, `groupby` 1.014, `ast.unparse` 1.013, `inspect` and `namedtuple` 1.009: the values that they make ask which form they have.
Counted again on `600c0a8`, the same way: mean 1.0019; `groupby` 1.0153, f-strings 1.0152, `namedtuple` 1.0099, `ast.unparse` 1.0094, `inspect` 1.0089, all others under 1.008. No function stands out in what the profile shows (start of the interpreter: 0.1 to 0.2 % more).
Not taken: to join the parts of an f-string into a `.str` without asking when all parts are `.str`. It is true (the spelling of `a + b` is that of `a`, then that of `b`), but `Value.str s` does not carry the proof that `s` has no mark: the function could only promise it. With the proof in the value it would be free; that is a change of `Value`.

### The proof in the value: a trial

`Value.str s` could carry `Plain s`, "no character of `s` is `escC`" (`s.toList.all (· != escC) = true`), a statement about the text that names no opaque function. Tried on `Value.lean` alone; nothing is converted.

- **Form.** `inductive Value … | text (t : Text)` with `Text := { s : String // Plain s }`, and `@[match_pattern, inline] def Value.str (s : String) {h : Plain s} := .text ⟨s, h⟩`. Patterns `.str s` stay as they are written. With the proof as a field of the constructor itself, `v@(.str _) => v` takes the value apart and makes it again: an allocation, and another object. As an explicit field it also breaks the patterns.
- **At run time.** The value has the same layout. In a small file (300 literals, 14 functions that match) the C is the same, function by function. In the real `Value.lean` it is not: some searches of `Dict`, `keyEqFast` and `PSet` come out with other branches (`Dict.findText.go`: 528 machine instructions, then 830; `Dict.setStr`: 328, then 308). Its speed is not measured: that needs the whole conversion, or these functions written otherwise.
- **`Value.lean`.** Three places to mend: the proof of `mkText_inj`, `isOther` (`is`), one `example`. `mkText` gives the proof from `hasEsc_eq`. 4.6 s to check before, 4.8 after.
- **Places.** 401 constructions of `.str` in the source of `VM/`, counted by a script that reads the text (so nearly): 282 ASCII literals and 1 other, 53 names, 48 calls, 9 `++`, 6 uses as a function, 2 others. The literals become `.lit "…"`, by a script; about 120 need a proof, or `mkText`. The 976 mentions of `mkText` do not change.
- **Literals.** `decide +kernel` proves one of 3000 characters in about 0.6 s, without `native_decide`; `rfl` stops between 100 and 200. 300 short ones add 2.5 s to a file; ours have 80 characters at most.
- **Lemmas.** `++` is proved. To prove: slices, joining, repetition, ASCII, digits, case, the text of a number.
- **What it would allow.** `text?` one-to-one on values; `mkText t.text = v` for every text value `v`; f-strings, `join`, slices without a search for the mark; no way left to make a `.str` with a mark by mistake, which `tests/texts.py` only looks for.
Decoding UTF-8 that is not ASCII: 1.009; a text full of characters of the last private plane: 4.6 times. `surrogateescape` on many bytes that are not UTF-8: 1.09.
