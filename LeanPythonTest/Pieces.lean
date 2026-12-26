import LeanPython.VM.Pieces
/- `pieces` and `beforeLast` against `splitOn`, on texts with nothing between two cuts, at the ends, and with characters of several bytes. -/
open LeanPython.VM

private def texts : List String := ["", " ", "  ", "a", "a b", " a", "a ", "a  b c ", "é ü", "日本 語", "a\nb c\n", "\x01x\x01", "k=v=w", "a.b.c", ".", "x."]
#guard texts.all fun s => pieces s 32 == s.splitOn " " && pieces s 10 == s.splitOn "\n" && pieces s 46 == s.splitOn "." && pieces s 1 == s.splitOn "\x01"
#guard texts.all fun s => beforeLast s 46 == match (s.splitOn ".").dropLast with | [] => none | l => some (".".intercalate l)
