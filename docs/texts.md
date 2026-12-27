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

- `Value.str s`: no mark in `s`, and the value holds the proof of it (`Plain s`: no character of `s` is `escC`). One character of the `String` is one code point; everything that was written and proved for texts holds.
- `Value.wide s`: `s` has a mark.
- `mkText s` looks for a mark and chooses (`mkText_inj`: one value for each text; `mkText_plain`: where `Plain s` is known there is nothing to look for). A text that loses its last such character is a `.str` again, whatever the operation.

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
Large texts that are not ASCII pay more, for each text that is made is read once in search of a mark: `tests/speed/accents.py`, 14 programs, 1.15 times `0284a2d` on `600c0a8` (json 1.78, `a < b` 1.73).

### The proof in the value

`inductive Value … | text (t : Text)`, with `Text := { s : String // Plain s }`. `.str s` is a pattern, and makes a value where the proof is given: `.str (a ++ b) (h := ha.append hb)`. A pattern that needs the proof is `.text ⟨a, ha⟩`. `.lit "…"` is a literal, whose characters the kernel reads (`decide +kernel`; no `native_decide`, no axiom but Lean's).

- The proof is gone when the program runs: a text is the same object, with the same `String` in its field 0, which C reads.
- It is no field of the constructor `Value` itself: `v@(.str _) => v` would then make the value again, another object (seen in the C).
- 401 constructions were converted, 27 December 2026: literals to `.lit`; `+`, `+=` and one step of an iterator with their proof; all others went through `mkText`, for want of a lemma: slices, pieces, padding, repetition, case, digits. Each lemma takes away a search.
- 64 programs: 1.0006 times `600c0a8`, mean, both without profile. `dataclass` 1.0137 for one call and 1.0012 for a hundred. `accents.py`: 1.18 times `0284a2d` meanwhile, where it was 1.15, for the `mkText` above.
- Then the lemmas, same day. `Plain.part`: a part of a text without a mark has none; `s[i:j]` (`Text.slice`) and the pieces of `split` (`piece`, `Whole`, `At`) are made with it, without a search. The proof needs `Ref.Fits s` and offsets of characters; without them, `mkText`. One character: `charV`. An f-string (`joinParts`) carries the proof from part to part.
- `Text.lt_eq`: `<` on two values reads a text only if it is not known to be below the surrogates, and gives what `ltP` gives. `foldP_eq`: `foldP s f a` is `(points s).foldl f a`, without the array of the code points when there is no mark (json, `ascii`, struct, pickle…).
- latin-1 and ASCII: a text all below the limit is written directly. This is tested, not proved equal to the general way.
- Still through `mkText`: padding, repetition, case, digits, `%`, `splitlines`, `strip`, the groups of `re`, `join`.
- `accents.py` against `0284a2d`: mean 0.94, of which latin-1 (0.20) is a large part. Above 1.05: `<` of two large texts that are almost equal 1.37 (both are read once for a surrogate, whose place in the order of `String` is wrong); `startswith` 1.11 (the test for a `.wide` argument at each call); `"%s%s"` 1.10 (the result is searched for a mark); `splitlines`, `strip`, `replace` 1.06. 64 programs: 0.9997 times `600c0a8`, the worst 1.0047.
- `tests/capi/same.c`: which object a text is after a way through C. `id()` is not the address that C has ([identity.md](identity.md)). It found that `PyUnicode_Substring` of a whole `.wide` gave a copy (`subStr`).
- Found on the way: `strip` of a text that is not ASCII, and the methods that have nothing to change in a `.wide`, gave a copy where CPython gives the text itself (`tests/conformance/text_identity.py`).
