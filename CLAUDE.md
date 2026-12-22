# LeanPython

Python 3.12 interpreter in Lean4, targeting the leanSpec Ethereum consensus spec.

## Build Commands

- `lake build` — build the LeanPython library and executable
- `lake test` — run tests (builds LeanPythonTest driver; `#guard` failures = build errors)
- `lake exe leanPython` — run the interpreter
- `./test_conformance.sh [name ...]` — compare `tests/conformance/*.py` with output recorded from CPython 3.12
- `./test_leanspec.sh`, `./test_leanspec_imports.sh` — run and import real leanSpec files
- leanSpec's own tests: from `references/leanSpec`,
  `leanPython -c "import sys, pytest; sys.path[1:1] = ['src', 'packages/testing/src']; sys.exit(pytest.main(['-q', 'tests/lean_spec/types']))"`
  (with `LEAN_ENV=test` in the environment)
- `export LEANPYTHON_LIB=$PWD/PythonLib/src` — use the Python library from disk, to test edits there without rebuilding

## Project Structure

```
LeanPython.lean          — umbrella import for the library
LeanPython/
  Lexer.lean         — tokenizer entry point (imports sub-modules, exposes tokenize)
  Lexer/
    Types.lean       — SourcePos, SourceSpan, TokenKind, Token, LexError
    Keywords.lean    — Python 3.12 keyword enum + lookup
    Operators.lean   — Operator and Delimiter enums
    State.lean       — LexerState, LexerM monad, char peek/advance helpers
    Char.lean        — Character classification (isIdentStart, isHexDigit, etc.)
    Number.lean      — Integer/float/imaginary literal lexing
    StringLit.lean   — String/bytes/raw/f-string literal lexing
    Indent.lean      — INDENT/DEDENT generation from leading whitespace
    Core.lean        — Main tokenization loop, operator dispatch
  AST.lean           — AST umbrella import
  AST/
    Types.lean       — Expr, Stmt, Module, and supporting types (mutual inductives)
  Parser.lean        — parser umbrella import
  Parser/
    Types.lean       — ParseError, ParserState, ParserM monad
    Combinators.lean — PEG combinators (attempt, many, sepBy, etc.)
    Tokens.lean      — Token matching helpers (expectKeyword, parseName, etc.)
    Expr.lean        — Expression parser (18 precedence levels)
    Stmt.lean        — Statement parser (simple + compound statements)
    Core.lean        — Entry point: parse : String → Except String Module
  Interpreter.lean   — interpreter umbrella import
  Interpreter/
    Core.lean        — Entry points: interpret (from Lean), runProgram (from the CLI)
  VM/
    Value.lean       — Value, Cell (single-threaded mutable reference), Dict, PSet, M := EIO Value
    Code.lean        — Resolved intermediate representation (IR)
    Compile.lean     — AST → IR: name resolution, comprehensions, yield/await lifted to statements
    Obj.lean         — Interpreter state, built-in classes, exceptions, attribute access, calls, class creation
    Ops.lean         — Operators, protocols (iteration, hashing, comparison), repr/str
    Text.lean        — str and bytes methods, % formatting, str.format
    NumFmt.lean      — Exact number ↔ text conversions
    Types.lean       — Constructors and methods of the other built-in types
    Eval.lean        — Expressions, statements, function calls, generators, imports
    Builtins.lean    — Built-in functions, exec/eval/compile, traceback text
    Regex.lean       — Regular expression parser and matcher
    Hash.lean        — MD5, SHA-1/2/3, SHAKE, BLAKE2, scrypt core
    Zlib.lean        — DEFLATE
    NdArray.lean     — Loops behind numpy
    Native.lean      — Native modules (math, _re, _json, _os, _time, _struct, _tools, sys)
    Lib.lean         — Registers the embedded Python library
  Interpreter/{Eval,Types}.lean, Runtime/, Runtime.lean, Stdlib/, Stdlib.lean
                     — former engine, no longer imported by anything
PythonLib.lean       — table of the embedded library modules
PythonLib/
  Embed.lean         — elaborator that embeds src/**/*.py at build time
  src/               — standard library and third-party replacements, in Python
Main.lean            — CLI entry point (reads .py file, parses, interprets)
LeanPythonTest.lean      — test driver root
LeanPythonTest/
  Basic.lean         — lexer tests (keywords, operators, numbers, strings, indent)
  Parser.lean        — parser tests (expressions, statements, integration)
  Interpreter.lean   — interpreter tests (#eval-based, IO assertions)
  Module.lean        — module system tests (imports, packages, relative imports)
  Stdlib.lean        — stdlib module tests (math, copy, functools, collections, etc.)
tests/conformance/   — Python programs (.py) with CPython 3.12's output (.out)
```

## Conventions

- CPython 3.12 is the reference: when a test and CPython disagree, fix the test. Record a new `.out` by running the `.py` with CPython 3.12.
- Library code that needs neither speed nor system access belongs in `PythonLib/src`; native helpers for it go in `toolsMod` (`VM/Native.lean`).
- A feature that is not supported must raise (`NotImplementedError`, `NotSupportedError`…), never return an invented result.
- Mutable state in `VM/` uses `Cell`/`mkCell`, not `IO.Ref`: values reachable from an `initialize`d `IO.Ref` are marked multi-threaded and get copied on every update.

## Code Style

- `set_option autoImplicit false` at the top of every file
- No trailing whitespace
- Follow existing patterns in the codebase
- Do NOT use `/-! ... -/` module doc comments inside `mutual` blocks (they are commands, not comments; use `-- ...` instead)
- Use `partial def` for all recursive parser/interpreter functions
- Structures cannot be in `mutual` blocks; use `inductive Foo where | mk : ...` instead
- `Std.HashMap` and `Std.HashSet` require `import Std.Data.HashMap` / `import Std.Data.HashSet`; use `{}` for empty (not `.empty`)
- Lean 4.29: `String.drop` returns `String.Slice`; use `String.ofList (s.toList.drop n)` for `String` result
- Lean 4.29: `Array.eraseIdx` requires bounds proof; use `(arr.toList.take i ++ arr.toList.drop (i+1)).toArray` instead

## Development Plan

See `PLAN.md` for the full phased development plan.
