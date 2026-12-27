/- `pyexpat`: an XML parser that behaves like expat 2.9.0 as seen through CPython's `pyexpat.c`.

The document is converted to UTF-8 first; the tokenizer (`xmltok_impl.c`), the state machine of the prolog (`xmlrole.c`) and
the processors (`xmlparse.c`) follow the original, so that errors, their positions and the order of events are the same. -/
import LeanPython.VM.Mod
import LeanPython.VM.Codec
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM.Expat

-- ============================================================
-- Characters
-- ============================================================

/-- Characters above U+007F that can start a name, as ranges. -/
def startRanges : String :=
  "c0-d6 d8-f6 f8-131 134-13e 141-148 14a-17e 180-1c3 1cd-1f0 1f4-1f5 1fa-217 250-2a8 2bb-2c1 386 388-38a 38c 38e-3a1 3a3-3ce 3d0-3d6 3da 3dc 3de 3e0 " ++
  "3e2-3f3 401-40c 40e-44f 451-45c 45e-481 490-4c4 4c7-4c8 4cb-4cc 4d0-4eb 4ee-4f5 4f8-4f9 531-556 559 561-586 5d0-5ea 5f0-5f2 621-63a 641-64a 671-6b7 " ++
  "6ba-6be 6c0-6ce 6d0-6d3 6d5 6e5-6e6 905-939 93d 958-961 985-98c 98f-990 993-9a8 9aa-9b0 9b2 9b6-9b9 9dc-9dd 9df-9e1 9f0-9f1 a05-a0a a0f-a10 a13-a28 " ++
  "a2a-a30 a32-a33 a35-a36 a38-a39 a59-a5c a5e a72-a74 a85-a8b a8d a8f-a91 a93-aa8 aaa-ab0 ab2-ab3 ab5-ab9 abd ae0 b05-b0c b0f-b10 b13-b28 b2a-b30 " ++
  "b32-b33 b36-b39 b3d b5c-b5d b5f-b61 b85-b8a b8e-b90 b92-b95 b99-b9a b9c b9e-b9f ba3-ba4 ba8-baa bae-bb5 bb7-bb9 c05-c0c c0e-c10 c12-c28 c2a-c33 " ++
  "c35-c39 c60-c61 c85-c8c c8e-c90 c92-ca8 caa-cb3 cb5-cb9 cde ce0-ce1 d05-d0c d0e-d10 d12-d28 d2a-d39 d60-d61 e01-e2e e30 e32-e33 e40-e45 e81-e82 e84 " ++
  "e87-e88 e8a e8d e94-e97 e99-e9f ea1-ea3 ea5 ea7 eaa-eab ead-eae eb0 eb2-eb3 ebd ec0-ec4 f40-f47 f49-f69 10a0-10c5 10d0-10f6 1100 1102-1103 1105-1107 " ++
  "1109 110b-110c 110e-1112 113c 113e 1140 114c 114e 1150 1154-1155 1159 115f-1161 1163 1165 1167 1169 116d-116e 1172-1173 1175 119e 11a8 11ab 11ae-11af " ++
  "11b7-11b8 11ba 11bc-11c2 11eb 11f0 11f9 1e00-1e9b 1ea0-1ef9 1f00-1f15 1f18-1f1d 1f20-1f45 1f48-1f4d 1f50-1f57 1f59 1f5b 1f5d 1f5f-1f7d 1f80-1fb4 " ++
  "1fb6-1fbc 1fbe 1fc2-1fc4 1fc6-1fcc 1fd0-1fd3 1fd6-1fdb 1fe0-1fec 1ff2-1ff4 1ff6-1ffc 2126 212a-212b 212e 2180-2182 3007 3021-3029 3041-3094 30a1-30fa " ++
  "3105-312c 4e00-9fa5 ac00-d7a3"
/-- Characters above U+007F allowed in names. -/
def nameRanges : String :=
  "b7 c0-d6 d8-f6 f8-131 134-13e 141-148 14a-17e 180-1c3 1cd-1f0 1f4-1f5 1fa-217 250-2a8 2bb-2c1 2d0-2d1 300-345 360-361 386-38a 38c 38e-3a1 3a3-3ce " ++
  "3d0-3d6 3da 3dc 3de 3e0 3e2-3f3 401-40c 40e-44f 451-45c 45e-481 483-486 490-4c4 4c7-4c8 4cb-4cc 4d0-4eb 4ee-4f5 4f8-4f9 531-556 559 561-586 591-5a1 " ++
  "5a3-5b9 5bb-5bd 5bf 5c1-5c2 5c4 5d0-5ea 5f0-5f2 621-63a 640-652 660-669 670-6b7 6ba-6be 6c0-6ce 6d0-6d3 6d5-6e8 6ea-6ed 6f0-6f9 901-903 905-939 " ++
  "93c-94d 951-954 958-963 966-96f 981-983 985-98c 98f-990 993-9a8 9aa-9b0 9b2 9b6-9b9 9bc 9be-9c4 9c7-9c8 9cb-9cd 9d7 9dc-9dd 9df-9e3 9e6-9f1 a02 " ++
  "a05-a0a a0f-a10 a13-a28 a2a-a30 a32-a33 a35-a36 a38-a39 a3c a3e-a42 a47-a48 a4b-a4d a59-a5c a5e a66-a74 a81-a83 a85-a8b a8d a8f-a91 a93-aa8 aaa-ab0 " ++
  "ab2-ab3 ab5-ab9 abc-ac5 ac7-ac9 acb-acd ae0 ae6-aef b01-b03 b05-b0c b0f-b10 b13-b28 b2a-b30 b32-b33 b36-b39 b3c-b43 b47-b48 b4b-b4d b56-b57 b5c-b5d " ++
  "b5f-b61 b66-b6f b82-b83 b85-b8a b8e-b90 b92-b95 b99-b9a b9c b9e-b9f ba3-ba4 ba8-baa bae-bb5 bb7-bb9 bbe-bc2 bc6-bc8 bca-bcd bd7 be7-bef c01-c03 " ++
  "c05-c0c c0e-c10 c12-c28 c2a-c33 c35-c39 c3e-c44 c46-c48 c4a-c4d c55-c56 c60-c61 c66-c6f c82-c83 c85-c8c c8e-c90 c92-ca8 caa-cb3 cb5-cb9 cbe-cc4 " ++
  "cc6-cc8 cca-ccd cd5-cd6 cde ce0-ce1 ce6-cef d02-d03 d05-d0c d0e-d10 d12-d28 d2a-d39 d3e-d43 d46-d48 d4a-d4d d57 d60-d61 d66-d6f e01-e2e e30-e3a " ++
  "e40-e4e e50-e59 e81-e82 e84 e87-e88 e8a e8d e94-e97 e99-e9f ea1-ea3 ea5 ea7 eaa-eab ead-eae eb0-eb9 ebb-ebd ec0-ec4 ec6 ec8-ecd ed0-ed9 f18-f19 " ++
  "f20-f29 f35 f37 f39 f3e-f47 f49-f69 f71-f84 f86-f8b f90-f95 f97 f99-fad fb1-fb7 fb9 10a0-10c5 10d0-10f6 1100 1102-1103 1105-1107 1109 110b-110c " ++
  "110e-1112 113c 113e 1140 114c 114e 1150 1154-1155 1159 115f-1161 1163 1165 1167 1169 116d-116e 1172-1173 1175 119e 11a8 11ab 11ae-11af 11b7-11b8 11ba " ++
  "11bc-11c2 11eb 11f0 11f9 1e00-1e9b 1ea0-1ef9 1f00-1f15 1f18-1f1d 1f20-1f45 1f48-1f4d 1f50-1f57 1f59 1f5b 1f5d 1f5f-1f7d 1f80-1fb4 1fb6-1fbc 1fbe " ++
  "1fc2-1fc4 1fc6-1fcc 1fd0-1fd3 1fd6-1fdb 1fe0-1fec 1ff2-1ff4 1ff6-1ffc 20d0-20dc 20e1 2126 212a-212b 212e 2180-2182 3005 3007 3021-302f 3031-3035 " ++
  "3041-3094 3099-309a 309d-309e 30a1-30fa 30fc-30fe 3105-312c 4e00-9fa5 ac00-d7a3"

/-- One bit per character of the basic plane. -/
def bitmap (s : String) : ByteArray := Id.run do
  let mut b := ByteArray.mk (Array.replicate 8192 0)
  let hex (s : String) : Nat := s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
  for r in s.splitOn " " do
    let l := r.splitOn "-"
    let lo := hex (l.headD "")
    for c in [lo : hex (l.getLastD "") + 1] do b := b.set! (c / 8) (b[c / 8]! ||| (1 <<< (c % 8).toUInt8))
  return b
-- made when first needed: a constant would be computed at each start of the interpreter
initialize startBits : Thunk ByteArray ← pure (Thunk.mk fun _ => bitmap startRanges)
initialize nameBits : Thunk ByteArray ← pure (Thunk.mk fun _ => bitmap nameRanges)

/-- What stands at a position: a character of so many bytes that is wanted, one that is not, the start of a character cut off by
the end of the data, or something that XML does not allow. -/
inductive Step where | ok (n : Nat) | no | part | bad
  deriving Inhabited, BEq

/-- Length of a well-formed character that is not ASCII, and its code. -/
@[inline] def multi (b : ByteArray) (p e : Nat) (c : UInt8) : Step × Nat :=
  let at' (i : Nat) := b[p + i]!.toNat
  let tr (i : Nat) := b[p + i]! &&& 0xC0 == 0x80
  if c < 0xC0 then (.bad, 0)
  else if c < 0xE0 then
    if e - p < 2 then (.part, 0) else if c < 0xC2 || !tr 1 then (.bad, 0) else (.ok 2, (c.toNat - 0xC0) * 64 + (at' 1 - 0x80))
  else if c < 0xF0 then
    if e - p < 3 then (.part, 0) else if !tr 1 || !tr 2 then (.bad, 0) else
      let n := (c.toNat - 0xE0) * 4096 + (at' 1 - 0x80) * 64 + (at' 2 - 0x80)
      if n < 0x800 || (n ≥ 0xD800 && n < 0xE000) || n ≥ 0xFFFE then (.bad, 0) else (.ok 3, n)
  else if c < 0xF5 then
    if e - p < 4 then (.part, 0) else if !tr 1 || !tr 2 || !tr 3 then (.bad, 0) else
      let n := (c.toNat - 0xF0) * 262144 + (at' 1 - 0x80) * 4096 + (at' 2 - 0x80) * 64 + (at' 3 - 0x80)
      if n < 0x10000 || n > 0x10FFFF then (.bad, 0) else (.ok 4, n)
  else (.bad, 0)

@[inline] def isWs (c : UInt8) : Bool := c == 32 || c == 10 || c == 9 || c == 13
@[inline] def isDig (c : UInt8) : Bool := c ≥ 48 && c ≤ 57
@[inline] def isAl (c : UInt8) : Bool := (c ≥ 97 && c ≤ 122) || (c ≥ 65 && c ≤ 90)
@[inline] def isHex (c : UInt8) : Bool := isDig c || (c ≥ 97 && c ≤ 102) || (c ≥ 65 && c ≤ 70)

/-- Character of a name. `ns`: names are split at colons, which are then not part of them. -/
@[inline] def nameStep (first ns : Bool) (b : ByteArray) (p e : Nat) : Step :=
  let c := b[p]!
  if c < 0x80 then
    if isAl c || c == 95 || (c == 58 && !ns) then .ok 1
    else if !first && (isDig c || c == 45 || c == 46) then .ok 1
    else .no
  else match multi b p e c with
    | (.ok n, k) =>
      let t := if first then startBits.get else nameBits.get
      if n < 4 && t[k / 8]! >>> (k % 8).toUInt8 &&& 1 == 1 then .ok n else .bad
    | (r, _) => r

/-- Any character of a document. -/
@[inline] def charStep (b : ByteArray) (p e : Nat) : Step :=
  let c := b[p]!
  if c < 0x80 then if c < 32 && !(c == 9 || c == 10 || c == 13) then .bad else .ok 1
  else (multi b p e c).1

-- ============================================================
-- Tokens
-- ============================================================

inductive Tok where
  | invalid | partial_ | partialChar | none | trailingCr | trailingRsqb
  | bom | xmlDecl | pi | comment | prologS | declOpen | declClose | name | nmtoken | poundName | or | percent | openParen
  | closeParen | openBracket | closeBracket | literal | paramEntityRef | instanceStart | nameQuestion | nameAsterisk | namePlus
  | condSectOpen | condSectClose | closeParenQuestion | closeParenAsterisk | closeParenPlus | comma | prefixedName
  | startTag | emptyTag | endTag | dataChars | dataNewline | cdataOpen | cdataClose | entityRef | charRef | valueS | ignoreSect
  deriving Inhabited, BEq

/-- Token, its end, and whether it reaches the end of the data so that more of it could follow. -/
structure R where
  t : Tok
  n : Nat := 0
  open_ : Bool := false
  deriving Inhabited

/-- Data to read and where it ends. -/
structure Cx where
  b : ByteArray
  e : Nat
  ns : Bool

@[inline] def Cx.nm (x : Cx) (first : Bool) (p : Nat) : Step := nameStep first x.ns x.b p x.e
@[inline] def Cx.ch (x : Cx) (p : Nat) : Step := charStep x.b p x.e
@[inline] def Cx.is (x : Cx) (p : Nat) (c : Char) : Bool := x.b[p]! == c.toNat.toUInt8

def part (p : Nat) : R := { t := .partial_, n := p }
def bad (p : Nat) : R := { t := .invalid, n := p }

/-- Runs over a name; `k` gets the position of the first character that is not part of it. -/
@[specialize] partial def nameRun (x : Cx) (s p : Nat) (k : Nat → R) : R :=
  if p ≥ x.e then part s else match x.nm false p with
    | .ok n => nameRun x s (p + n) k
    | .no => k p
    | .part => { t := .partialChar, n := s }
    | .bad => bad p

partial def scanComment (x : Cx) (s p : Nat) : R :=
  if p ≥ x.e then part s else if !x.is p '-' then bad p else go (p + 1)
where go (p : Nat) : R :=
  if p ≥ x.e then part s
  else if x.is p '-' then
    if p + 1 ≥ x.e then part s
    else if x.is (p + 1) '-' then
      if p + 2 ≥ x.e then part s else if x.is (p + 2) '>' then { t := .comment, n := p + 3 } else bad (p + 2)
    else go (p + 1)
  else match x.ch p with
    | .ok n => go (p + n) | .part => { t := .partialChar, n := s } | _ => bad p

/-- `some isDecl`, or `none` for a reserved target. -/
def piTarget (x : Cx) (a z : Nat) : Option Bool :=
  if z - a != 3 then some false else
    let c (i : Nat) := (Char.ofNat x.b[a + i]!.toNat)
    if (c 0).toLower == 'x' && (c 1).toLower == 'm' && (c 2).toLower == 'l' then if c 0 == 'x' && c 1 == 'm' && c 2 == 'l' then some true else none
    else some false

partial def scanPi (x : Cx) (s a : Nat) : R :=
  if a ≥ x.e then part s else match x.nm true a with
    | .part => { t := .partialChar, n := s }
    | .no | .bad => bad a
    | .ok n => nameRun x s (a + n) fun p =>
      if isWs x.b[p]! then match piTarget x a p with
        | none => bad p
        | some d => go d (p + 1)
      else if x.is p '?' then match piTarget x a p with
        | none => bad p
        | some d => if p + 1 ≥ x.e then part s else if x.is (p + 1) '>' then { t := if d then .xmlDecl else .pi, n := p + 2 } else bad (p + 1)
      else bad p
where go (d : Bool) (p : Nat) : R :=
  if p ≥ x.e then part s
  else if x.is p '?' then
    if p + 1 ≥ x.e then part s else if x.is (p + 1) '>' then { t := if d then .xmlDecl else .pi, n := p + 2 } else go d (p + 1)
  else match x.ch p with
    | .ok n => go d (p + n) | .part => { t := .partialChar, n := s } | _ => bad p

/-- After `<!`. -/
partial def scanDecl (x : Cx) (s p : Nat) : R :=
  if p ≥ x.e then part s
  else if x.is p '-' then scanComment x s (p + 1)
  else if x.is p '[' then { t := .condSectOpen, n := p + 1 }
  else if isAl x.b[p]! || x.is p '_' then go (p + 1)
  else bad p
where go (p : Nat) : R :=
  if p ≥ x.e then part s
  else
    let c := x.b[p]!
    if c == 37 then
      if p + 1 ≥ x.e then part s
      else if isWs x.b[p + 1]! || x.is (p + 1) '%' then bad p else { t := .declOpen, n := p }
    else if isWs c then { t := .declOpen, n := p }
    else if isAl c || c == 95 then go (p + 1)
    else bad p

def scanCdataOpen (x : Cx) (s p : Nat) : R := Id.run do
  if x.e - p < 6 then return part s
  for (c, i) in "CDATA[".toList.zipIdx do if !x.is (p + i) c then return bad (p + i)
  return { t := .cdataOpen, n := p + 6 }

partial def scanEndTag (x : Cx) (s p : Nat) : R :=
  if p ≥ x.e then part s else match x.nm true p with
    | .part => { t := .partialChar, n := s }
    | .no | .bad => bad p
    | .ok n => name (p + n)
where
  name (p : Nat) : R := nameRun x s p fun p =>
    if isWs x.b[p]! then sp (p + 1) else if x.is p ':' then name (p + 1) else if x.is p '>' then { t := .endTag, n := p + 1 } else bad p
  sp (p : Nat) : R :=
    if p ≥ x.e then part s else if isWs x.b[p]! then sp (p + 1) else if x.is p '>' then { t := .endTag, n := p + 1 } else bad p

partial def digits (x : Cx) (s p : Nat) (hex : Bool) (first : Bool := true) : R :=
  if p ≥ x.e then part s
  else
    let c := x.b[p]!
    if isDig c || (hex && isHex c) then digits x s (p + 1) hex false
    else if c == 59 && !first then { t := .charRef, n := p + 1 } else bad p

/-- After `&`. -/
def scanRef (x : Cx) (s p : Nat) : R :=
  if p ≥ x.e then part s
  else if x.is p '#' then
    if p + 1 ≥ x.e then part s else if x.is (p + 1) 'x' then digits x s (p + 2) true else digits x s (p + 1) false
  else match x.nm true p with
    | .part => { t := .partialChar, n := s }
    | .no | .bad => bad p
    | .ok n => nameRun x s (p + n) fun p => if x.is p ';' then { t := .entityRef, n := p + 1 } else bad p

/-- Name with at most one colon, whose first character has been read. -/
@[specialize] def qname (x : Cx) (s p : Nat) (k : Nat → R) : R :=
  nameRun x s p fun p =>
    if x.is p ':' then
      if p + 1 ≥ x.e then part s else match x.nm true (p + 1) with
        | .part => { t := .partialChar, n := s }
        | .no | .bad => bad (p + 1)
        | .ok n => nameRun x s (p + 1 + n) k
    else k p

partial def scanAtts (x : Cx) (s p : Nat) : R :=
  qname x s p fun p => if isWs x.b[p]! then eq (p + 1) else if x.is p '=' then quote (p + 1) else bad p
where
  eq (p : Nat) : R := if p ≥ x.e then part s else if x.is p '=' then quote (p + 1) else if isWs x.b[p]! then eq (p + 1) else bad p
  quote (p : Nat) : R :=
    if p ≥ x.e then part s else
      let c := x.b[p]!
      if c == 34 || c == 39 then value c (p + 1) else if isWs c then quote (p + 1) else bad p
  value (q : UInt8) (p : Nat) : R :=
    if p ≥ x.e then part s else
      let c := x.b[p]!
      if c == q then after (p + 1)
      else if c == 38 then
        let r := scanRef x s (p + 1)
        if r.t matches .invalid | .partial_ | .partialChar then r else value q r.n
      else if c == 60 then bad p
      else match x.ch p with
        | .ok n => value q (p + n) | .part => { t := .partialChar, n := s } | _ => bad p
  after (p : Nat) : R :=
    if p ≥ x.e then part s else if isWs x.b[p]! then more (p + 1) else last p
  last (p : Nat) : R :=
    if x.is p '>' then { t := .startTag, n := p + 1 }
    else if x.is p '/' then if p + 1 ≥ x.e then part s else if x.is (p + 1) '>' then { t := .emptyTag, n := p + 2 } else bad (p + 1)
    else bad p
  more (p : Nat) : R :=
    if p ≥ x.e then part s else if isWs x.b[p]! then more (p + 1) else match x.nm true p with
      | .ok n => scanAtts x s (p + n)
      | .no => last p
      | .part => { t := .partialChar, n := s }
      | .bad => bad p

/-- After `<`. -/
def scanLt (x : Cx) (s p : Nat) : R :=
  if p ≥ x.e then part s else match x.nm true p with
    | .part => { t := .partialChar, n := s }
    | .bad => bad p
    | .ok n => qname x s (p + n) fun p => if isWs x.b[p]! then scanAtts.more x s (p + 1) else scanAtts.last x s p
    | .no =>
      if x.is p '!' then
        if p + 1 ≥ x.e then part s else if x.is (p + 1) '-' then scanComment x s (p + 2) else if x.is (p + 1) '[' then scanCdataOpen x s (p + 2) else bad (p + 1)
      else if x.is p '?' then scanPi x s (p + 1)
      else if x.is p '/' then scanEndTag x s (p + 1)
      else bad p

partial def contentTok (x : Cx) (s : Nat) : R :=
  if s ≥ x.e then { t := .none, n := s } else
    let c := x.b[s]!
    if c == 60 then scanLt x s (s + 1)
    else if c == 38 then scanRef x s (s + 1)
    else if c == 13 then if s + 1 ≥ x.e then { t := .trailingCr, n := s } else { t := .dataNewline, n := if x.is (s + 1) '\n' then s + 2 else s + 1 }
    else if c == 10 then { t := .dataNewline, n := s + 1 }
    else if c == 93 then
      if s + 1 ≥ x.e then { t := .trailingRsqb, n := s }
      else if !x.is (s + 1) ']' then run (s + 1)
      else if s + 2 ≥ x.e then { t := .trailingRsqb, n := s }
      else if !x.is (s + 2) '>' then run (s + 1)
      else bad (s + 2)
    else match x.ch s with
      | .ok n => run (s + n) | .part => { t := .partialChar, n := s } | _ => bad s
where run (p : Nat) : R :=
  if p ≥ x.e then { t := .dataChars, n := p } else
    let c := x.b[p]!
    if c == 93 then
      if x.e - p ≥ 2 then
        if !x.is (p + 1) ']' then run (p + 1)
        else if x.e - p ≥ 3 then if !x.is (p + 2) '>' then run (p + 1) else bad (p + 2)
        else { t := .dataChars, n := p }
      else { t := .dataChars, n := p }
    else if c == 38 || c == 60 || c == 13 || c == 10 then { t := .dataChars, n := p }
    else match x.ch p with
      | .ok n => run (p + n) | _ => { t := .dataChars, n := p }

partial def cdataTok (x : Cx) (s : Nat) : R :=
  if s ≥ x.e then { t := .none, n := s } else
    let c := x.b[s]!
    if c == 93 then
      if s + 1 ≥ x.e then part s
      else if !x.is (s + 1) ']' then run (s + 1)
      else if s + 2 ≥ x.e then part s
      else if x.is (s + 2) '>' then { t := .cdataClose, n := s + 3 } else run (s + 1)
    else if c == 13 then if s + 1 ≥ x.e then part s else { t := .dataNewline, n := if x.is (s + 1) '\n' then s + 2 else s + 1 }
    else if c == 10 then { t := .dataNewline, n := s + 1 }
    else match x.ch s with
      | .ok n => run (s + n) | .part => { t := .partialChar, n := s } | _ => bad s
where run (p : Nat) : R :=
  if p ≥ x.e then { t := .dataChars, n := p } else
    let c := x.b[p]!
    if c == 93 || c == 13 || c == 10 then { t := .dataChars, n := p }
    else match x.ch p with
      | .ok n => run (p + n) | _ => { t := .dataChars, n := p }

/-- Rest of an `IGNORE` section. -/
partial def ignoreTok (x : Cx) (s : Nat) : R := go s 0
where go (p level : Nat) : R :=
  if p ≥ x.e then part s
  else if x.is p '<' && p + 1 ≥ x.e then part s
  else if x.is p '<' && x.is (p + 1) '!' then
    if p + 2 ≥ x.e then part s else if x.is (p + 2) '[' then go (p + 3) (level + 1) else go (p + 2) level
  else if x.is p ']' && p + 1 ≥ x.e then part s
  else if x.is p ']' && x.is (p + 1) ']' then
    if p + 2 ≥ x.e then part s
    else if x.is (p + 2) '>' then if level == 0 then { t := .ignoreSect, n := p + 3 } else go (p + 3) (level - 1)
    else go (p + 1) level
  else match x.ch p with
    | .ok n => go (p + n) level | .part => { t := .partialChar, n := s } | _ => bad p

/-- Token of a declaration made of name characters. -/
partial def nameTok (x : Cx) (s p : Nat) (t : Tok) : R :=
  if p ≥ x.e then { t, n := x.e, open_ := true } else match x.nm false p with
    | .ok n => nameTok x s (p + n) t
    | .part => { t := .partialChar, n := s }
    | .bad => bad p
    | .no =>
      let c := x.b[p]!
      if c == 62 || c == 41 || c == 44 || c == 124 || c == 91 || c == 37 || isWs c then { t, n := p }
      else if c == 58 then
        if t == .name then
          if p + 1 ≥ x.e then { t := .prefixedName, n := x.e, open_ := true } else match x.nm false (p + 1) with
            | .ok n => nameTok x s (p + 1 + n) .prefixedName
            | .part => { t := .partialChar, n := s }
            | .bad => bad (p + 1)
            | .no => nameTok x s (p + 1) .nmtoken
        else nameTok x s (p + 1) .nmtoken
      else if c == 43 || c == 42 || c == 63 then
        if t == .nmtoken then bad p else { t := if c == 43 then .namePlus else if c == 42 then .nameAsterisk else .nameQuestion, n := p + 1 }
      else bad p

partial def scanLit (x : Cx) (q : UInt8) (s p : Nat) : R :=
  if p ≥ x.e then part s
  else if x.b[p]! == q then
    if p + 1 ≥ x.e then { t := .literal, n := x.e, open_ := true }
    else
      let c := x.b[p + 1]!
      if isWs c || c == 62 || c == 37 || c == 91 then { t := .literal, n := p + 1 } else bad (p + 1)
  else match x.ch p with
    | .ok n => scanLit x q s (p + n) | .part => { t := .partialChar, n := s } | _ => bad p

partial def prologTok (x : Cx) (s : Nat) : R :=
  if s ≥ x.e then { t := .none, n := s } else
    let c := x.b[s]!
    let one (t : Tok) : R := { t, n := s + 1 }
    let q := s + 1
    if c == 34 || c == 39 then scanLit x c s q
    else if c == 60 then
      if q ≥ x.e then part s
      else if x.is q '!' then scanDecl x s (q + 1)
      else if x.is q '?' then scanPi x s (q + 1)
      else if isAl x.b[q]! || x.is q '_' || (x.is q ':' && !x.ns) || (x.b[q]! ≥ 0xC0 && x.b[q]! < 0xF5) then { t := .instanceStart, n := s }
      else bad q
    else if c == 13 && q == x.e then { t := .prologS, n := x.e, open_ := true }
    else if isWs c then sp q
    else if c == 37 then
      if q ≥ x.e then part s
      else if isWs x.b[q]! || x.is q '%' then { t := .percent, n := q }
      else match x.nm true q with
        | .part => { t := .partialChar, n := s }
        | .no | .bad => bad q
        | .ok n => nameRun x s (q + n) fun p => if x.is p ';' then { t := .paramEntityRef, n := p + 1 } else bad p
    else if c == 44 then one .comma
    else if c == 91 then one .openBracket
    else if c == 93 then
      if q ≥ x.e then { t := .closeBracket, n := x.e, open_ := true }
      else if x.is q ']' then
        if q + 1 ≥ x.e then part s else if x.is (q + 1) '>' then { t := .condSectClose, n := q + 2 } else { t := .closeBracket, n := q }
      else { t := .closeBracket, n := q }
    else if c == 40 then one .openParen
    else if c == 41 then
      if q ≥ x.e then { t := .closeParen, n := x.e, open_ := true }
      else
        let d := x.b[q]!
        if d == 42 then { t := .closeParenAsterisk, n := q + 1 }
        else if d == 63 then { t := .closeParenQuestion, n := q + 1 }
        else if d == 43 then { t := .closeParenPlus, n := q + 1 }
        else if isWs d || d == 62 || d == 44 || d == 124 || d == 41 then { t := .closeParen, n := q }
        else bad q
    else if c == 124 then one .or
    else if c == 62 then one .declClose
    else if c == 35 then
      if q ≥ x.e then part s else match x.nm true q with
        | .part => { t := .partialChar, n := s }
        | .no | .bad => bad q
        | .ok n => pound (q + n)
    else match x.nm true s with
      | .ok n => nameTok x s (s + n) .name
      | .part => { t := .partialChar, n := s }
      | r =>
        if c == 58 then nameTok x s q .nmtoken
        else match x.nm false s with
          | .ok n => nameTok x s (s + n) .nmtoken
          | .no | .bad => bad s
          | .part => let _ := r; { t := .partialChar, n := s }
where
  sp (p : Nat) : R :=
    if p ≥ x.e then { t := .prologS, n := p }
    -- a CR/LF pair is not split
    else if isWs x.b[p]! && !(x.is p '\r' && p + 1 == x.e) then sp (p + 1)
    else { t := .prologS, n := p }
  pound (p : Nat) : R :=
    if p ≥ x.e then { t := .poundName, n := x.e, open_ := true } else match x.nm false p with
      | .ok n => pound (p + n)
      | .part => { t := .partialChar, n := s }
      | .bad => bad p
      | .no =>
        let c := x.b[p]!
        if isWs c || c == 41 || c == 62 || c == 37 || c == 124 then { t := .poundName, n := p } else bad p

/-- Pieces of an attribute value. -/
partial def attTok (x : Cx) (s : Nat) : R :=
  if s ≥ x.e then { t := .none, n := s } else
    let c := x.b[s]!
    if c == 38 then scanRef x s (s + 1)
    else if c == 60 then bad s
    else if c == 10 then { t := .dataNewline, n := s + 1 }
    else if c == 13 then if s + 1 ≥ x.e then { t := .trailingCr, n := s } else { t := .dataNewline, n := if x.is (s + 1) '\n' then s + 2 else s + 1 }
    else if c == 32 || c == 9 then { t := .valueS, n := s + 1 }
    else run s
where run (p : Nat) : R :=
  if p ≥ x.e then { t := .dataChars, n := x.e } else
    let c := x.b[p]!
    if c == 60 then bad p else if c == 38 || isWs c then { t := .dataChars, n := p } else run (p + 1)

/-- Pieces of the value of an entity. -/
partial def valTok (x : Cx) (s : Nat) : R :=
  if s ≥ x.e then { t := .none, n := s } else
    let c := x.b[s]!
    if c == 38 then scanRef x s (s + 1)
    else if c == 37 then
      let r := (prologTok x s)
      if r.t == .percent then bad s else r
    else if c == 10 then { t := .dataNewline, n := s + 1 }
    else if c == 13 then if s + 1 ≥ x.e then { t := .trailingCr, n := s } else { t := .dataNewline, n := if x.is (s + 1) '\n' then s + 2 else s + 1 }
    else run s
where run (p : Nat) : R :=
  if p ≥ x.e then { t := .dataChars, n := x.e } else
    let c := x.b[p]!
    if c == 38 || c == 37 || c == 10 || c == 13 then { t := .dataChars, n := p } else run (p + 1)

/-- Number of a character reference, `none` if it is not a character of XML. -/
def charRefNum (b : ByteArray) (s e : Nat) : Option Nat := Id.run do
  let hex := b[s + 2]! == 120
  let mut n := 0
  for i in [(if hex then s + 3 else s + 2) : e - 1] do
    let c := b[i]!.toNat
    n := if hex then n * 16 + (if c < 58 then c - 48 else if c < 71 then c - 55 else c - 87) else n * 10 + (c - 48)
    if n ≥ 0x110000 then return none
  if (n ≥ 0xD800 && n < 0xE000) || n == 0xFFFE || n == 0xFFFF then return none
  if n < 32 && !(n == 9 || n == 10 || n == 13) then return none
  return some n

partial def nameEnd (ns : Bool) (b : ByteArray) (p : Nat) : Nat :=
  if p < b.size then match nameStep false ns b p b.size with
    | .ok n => nameEnd ns b (p + n)
    | _ => if b[p]! == 58 then nameEnd ns b (p + 1) else p
  else p

def str (b : ByteArray) (i j : Nat) : String := ofRaw ((String.fromUTF8? (b.extract i j)).getD "")
def same (b : ByteArray) (i j : Nat) (w : String) : Bool := j - i == w.utf8ByteSize && str b i j == w

-- ============================================================
-- Roles of the tokens of the prolog
-- ============================================================

inductive H where
  | prolog0 | prolog1 | prolog2 | doctype0 | doctype1 | doctype2 | doctype3 | doctype4 | doctype5 | internalSubset
  | entity0 | entity1 | entity2 | entity3 | entity4 | entity5 | entity6 | entity7 | entity8 | entity9 | entity10
  | notation0 | notation1 | notation2 | notation3 | notation4
  | attlist0 | attlist1 | attlist2 | attlist3 | attlist4 | attlist5 | attlist6 | attlist7 | attlist8 | attlist9
  | element0 | element1 | element2 | element3 | element4 | element5 | element6 | element7
  | externalSubset0 | externalSubset1 | condSect0 | condSect1 | condSect2 | declClose | error
  deriving Inhabited, BEq

inductive Role where
  | error | none | xmlDecl | instanceStart
  | doctypeNone | doctypeName | doctypeSystemId | doctypePublicId | doctypeInternalSubset | doctypeClose
  | generalEntityName | paramEntityName | entityNone | entityValue | entitySystemId | entityPublicId | entityComplete | entityNotationName
  | notationNone | notationName | notationSystemId | notationNoSystemId | notationPublicId
  | attributeName | attributeType (i : Nat) | attributeEnumValue | attributeNotationValue | attlistNone | attlistElementName
  | impliedAttributeValue | requiredAttributeValue | defaultAttributeValue | fixedAttributeValue
  | elementNone | elementName | contentAny | contentEmpty | contentPcdata | groupOpen | groupClose (q : Nat) | groupChoice | groupSequence
  | contentElement (q : Nat) | pi | comment | textDecl | ignoreSect | innerParamEntityRef | paramEntityRef
  deriving Inhabited, BEq

structure St where
  h : H := .prolog0
  roleNone : Role := .none
  level : Nat := 0
  includeLevel : Nat := 0
  documentEntity : Bool := true
  inEntityValue : Bool := false
  deriving Inhabited

def attTypes : List String := ["CDATA", "ID", "IDREF", "IDREFS", "ENTITY", "ENTITIES", "NMTOKEN", "NMTOKENS"]

/-- `m k w`: the word at `k` bytes after the start of the token is `w`. -/
partial def role (st : St) (t : Tok) (b : ByteArray) (s e : Nat) : Role × St :=
  let m (k : Nat) (w : String) : Bool := same b (s + k) e w
  let top : St := { st with h := if st.documentEntity then .internalSubset else .externalSubset1 }
  let to (h : H) (r : Role) : Role × St := (r, { st with h })
  let stay (r : Role) : Role × St := (r, st)
  let close (r n : Role) : Role × St := (r, { st with h := .declClose, roleNone := n })
  let common (_ : Unit) : Role × St :=
    if !st.documentEntity && t == .paramEntityRef then stay .innerParamEntityRef else to .error .error
  let dn := Role.doctypeNone; let en := Role.entityNone; let nn := Role.notationNone; let an := Role.attlistNone; let ln := Role.elementNone
  let nm := t == .name
  let nameLike := t == .name || t == .prefixedName
  -- white space is allowed everywhere but means nothing
  let ws := t == .prologS
  match st.h with
  | .prolog0 | .prolog1 => match t with
    | .prologS => to .prolog1 .none
    | .xmlDecl => if st.h == .prolog0 then to .prolog1 .xmlDecl else common ()
    | .pi => to .prolog1 .pi
    | .comment => to .prolog1 .comment
    | .bom => stay .none
    | .declOpen => if m 2 "DOCTYPE" then to .doctype0 dn else common ()
    | .instanceStart => to .error .instanceStart
    | _ => common ()
  | .prolog2 => match t with
    | .prologS => stay .none | .pi => stay .pi | .comment => stay .comment
    | .instanceStart => to .error .instanceStart
    | _ => common ()
  | .doctype0 => if ws then stay dn else if nameLike then to .doctype1 .doctypeName else common ()
  | .doctype1 =>
    if ws then stay dn else if t == .openBracket then to .internalSubset .doctypeInternalSubset
    else if t == .declClose then to .prolog2 .doctypeClose
    else if nm && m 0 "SYSTEM" then to .doctype3 dn else if nm && m 0 "PUBLIC" then to .doctype2 dn else common ()
  | .doctype2 => if ws then stay dn else if t == .literal then to .doctype3 .doctypePublicId else common ()
  | .doctype3 => if ws then stay dn else if t == .literal then to .doctype4 .doctypeSystemId else common ()
  | .doctype4 =>
    if ws then stay dn else if t == .openBracket then to .internalSubset .doctypeInternalSubset
    else if t == .declClose then to .prolog2 .doctypeClose else common ()
  | .doctype5 => if ws then stay dn else if t == .declClose then to .prolog2 .doctypeClose else common ()
  | .internalSubset => subset common
  | .externalSubset0 =>
    if t == .xmlDecl then to .externalSubset1 .textDecl else role { st with h := .externalSubset1 } t b s e
  | .externalSubset1 => match t with
    | .condSectOpen => to .condSect0 .none
    | .condSectClose => if st.includeLevel == 0 then common () else (.none, { st with includeLevel := st.includeLevel - 1 })
    | .prologS => stay .none
    | .closeBracket => common ()
    | .none => if st.includeLevel != 0 then common () else stay .none
    | _ => subset common
  | .entity0 => if ws then stay en else if t == .percent then to .entity1 en else if nm then to .entity2 .generalEntityName else common ()
  | .entity1 => if ws then stay en else if nm then to .entity7 .paramEntityName else common ()
  | .entity2 =>
    if ws then stay en else if nm && m 0 "SYSTEM" then to .entity4 en else if nm && m 0 "PUBLIC" then to .entity3 en
    else if t == .literal then close .entityValue en else common ()
  | .entity3 => if ws then stay en else if t == .literal then to .entity4 .entityPublicId else common ()
  | .entity4 => if ws then stay en else if t == .literal then to .entity5 .entitySystemId else common ()
  | .entity5 =>
    if ws then stay en else if t == .declClose then (.entityComplete, top) else if nm && m 0 "NDATA" then to .entity6 en else common ()
  | .entity6 => if ws then stay en else if nm then close .entityNotationName en else common ()
  | .entity7 =>
    if ws then stay en else if nm && m 0 "SYSTEM" then to .entity9 en else if nm && m 0 "PUBLIC" then to .entity8 en
    else if t == .literal then close .entityValue en else common ()
  | .entity8 => if ws then stay en else if t == .literal then to .entity9 .entityPublicId else common ()
  | .entity9 => if ws then stay en else if t == .literal then to .entity10 .entitySystemId else common ()
  | .entity10 => if ws then stay en else if t == .declClose then (.entityComplete, top) else common ()
  | .notation0 => if ws then stay nn else if nm then to .notation1 .notationName else common ()
  | .notation1 => if ws then stay nn else if nm && m 0 "SYSTEM" then to .notation3 nn else if nm && m 0 "PUBLIC" then to .notation2 nn else common ()
  | .notation2 => if ws then stay nn else if t == .literal then to .notation4 .notationPublicId else common ()
  | .notation3 => if ws then stay nn else if t == .literal then close .notationSystemId nn else common ()
  | .notation4 =>
    if ws then stay nn else if t == .literal then close .notationSystemId nn else if t == .declClose then (.notationNoSystemId, top) else common ()
  | .attlist0 => if ws then stay an else if nameLike then to .attlist1 .attlistElementName else common ()
  | .attlist1 => if ws then stay an else if t == .declClose then (an, top) else if nameLike then to .attlist2 .attributeName else common ()
  | .attlist2 =>
    if ws then stay an else if t == .openParen then to .attlist3 an
    else if nm then match attTypes.findIdx? (m 0 ·) with
      | some i => to .attlist8 (.attributeType i)
      | none => if m 0 "NOTATION" then to .attlist5 an else common ()
    else common ()
  | .attlist3 => if ws then stay an else if nameLike || t == .nmtoken then to .attlist4 .attributeEnumValue else common ()
  | .attlist4 => if ws then stay an else if t == .closeParen then to .attlist8 an else if t == .or then to .attlist3 an else common ()
  | .attlist5 => if ws then stay an else if t == .openParen then to .attlist6 an else common ()
  | .attlist6 => if ws then stay an else if nm then to .attlist7 .attributeNotationValue else common ()
  | .attlist7 => if ws then stay an else if t == .closeParen then to .attlist8 an else if t == .or then to .attlist6 an else common ()
  | .attlist8 =>
    if ws then stay an else if t == .literal then to .attlist1 .defaultAttributeValue
    else if t == .poundName then
      if m 1 "IMPLIED" then to .attlist1 .impliedAttributeValue else if m 1 "REQUIRED" then to .attlist1 .requiredAttributeValue
      else if m 1 "FIXED" then to .attlist9 an else common ()
    else common ()
  | .attlist9 => if ws then stay an else if t == .literal then to .attlist1 .fixedAttributeValue else common ()
  | .element0 => if ws then stay ln else if nameLike then to .element1 .elementName else common ()
  | .element1 =>
    if ws then stay ln else if nm && m 0 "EMPTY" then close .contentEmpty ln else if nm && m 0 "ANY" then close .contentAny ln
    else if t == .openParen then (.groupOpen, { st with h := .element2, level := 1 }) else common ()
  | .element2 | .element6 => match t with
    | .prologS => stay ln
    | .poundName => if st.h == .element2 && m 1 "PCDATA" then to .element3 .contentPcdata else common ()
    | .openParen => (.groupOpen, { st with h := .element6, level := st.level + 1 })
    | .name | .prefixedName => to .element7 (.contentElement 0)
    | .nameQuestion => to .element7 (.contentElement 1)
    | .nameAsterisk => to .element7 (.contentElement 2)
    | .namePlus => to .element7 (.contentElement 3)
    | _ => common ()
  | .element3 =>
    if ws then stay ln else if t == .closeParen then close (.groupClose 0) ln else if t == .closeParenAsterisk then close (.groupClose 2) ln
    else if t == .or then to .element4 ln else common ()
  | .element4 => if ws then stay ln else if nameLike then to .element5 (.contentElement 0) else common ()
  | .element5 => if ws then stay ln else if t == .closeParenAsterisk then close (.groupClose 2) ln else if t == .or then to .element4 ln else common ()
  | .element7 =>
    let cl (q : Nat) : Role × St :=
      if st.level ≤ 1 then (.groupClose q, { st with h := .declClose, roleNone := ln, level := 0 }) else (.groupClose q, { st with level := st.level - 1 })
    match t with
    | .prologS => stay ln
    | .closeParen => cl 0 | .closeParenQuestion => cl 1 | .closeParenAsterisk => cl 2 | .closeParenPlus => cl 3
    | .comma => to .element6 .groupSequence
    | .or => to .element6 .groupChoice
    | _ => common ()
  | .condSect0 => if ws then stay .none else if nm && m 0 "INCLUDE" then to .condSect1 .none else if nm && m 0 "IGNORE" then to .condSect2 .none else common ()
  | .condSect1 => if ws then stay .none else if t == .openBracket then (.none, { st with h := .externalSubset1, includeLevel := st.includeLevel + 1 }) else common ()
  | .condSect2 => if ws then stay .none else if t == .openBracket then to .externalSubset1 .ignoreSect else common ()
  | .declClose => if ws then stay st.roleNone else if t == .declClose then (st.roleNone, top) else common ()
  | .error => stay .none
where subset (common : Unit → Role × St) : Role × St :=
  let to (h : H) (r : Role) : Role × St := (r, { st with h })
  match t with
  | .prologS | .none => (.none, st)
  | .declOpen =>
    if same b (s + 2) e "ENTITY" then to .entity0 .entityNone else if same b (s + 2) e "ATTLIST" then to .attlist0 .attlistNone
    else if same b (s + 2) e "ELEMENT" then to .element0 .elementNone else if same b (s + 2) e "NOTATION" then to .notation0 .notationNone
    else common ()
  | .pi => (.pi, st)
  | .comment => (.comment, st)
  | .paramEntityRef => (.paramEntityRef, st)
  | .closeBracket => to .doctype5 .doctypeNone
  | _ => common ()

end LeanPython.VM.Expat
