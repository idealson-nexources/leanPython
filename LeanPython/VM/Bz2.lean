/- bzip2, as in libbzip2 1.0.8. The compressor makes the same choices; only the start index of a perfectly periodic block may differ. -/
set_option autoImplicit false

namespace LeanPython.VM.Bz2

def crcTab : Array UInt32 := (Array.range 256).map fun (n : Nat) =>
  (List.range 8).foldl (fun (c : UInt32) _ => if c &&& 0x80000000 != 0 then (c <<< 1) ^^^ 0x04C11DB7 else c <<< 1) ((UInt32.ofNat n) <<< (24 : UInt32))
@[inline] def crcStep (c : UInt32) (b : UInt8) : UInt32 := (c <<< 8) ^^^ crcTab[((c >>> 24) ^^^ b.toUInt32).toNat]!

-- ============================================================
-- Decompression
-- ============================================================

/-- Table of a Huffman code: `len + 32 * symbol` for the codes of at most 10 bits, found by their first bits; for the others
the limits by length. -/
structure Huff where
  quick : Array Nat := #[]
  /-- By length: first code beyond, aligned to 20 bits; what to subtract from the code; symbols in order. -/
  limit : Array Nat := #[]
  base : Array Int := #[]
  perm : Array Nat := #[]
  deriving Inhabited

def Huff.of (lens : Array Nat) : Huff := Id.run do
  let mut perm := #[]
  let mut limit := Array.replicate 21 0
  let mut base := Array.replicate 21 (0 : Int)
  let mut quick := Array.replicate 1024 0
  let mut code : Nat := 0
  for l in [1:21] do
    code := code * 2
    base := base.set! l ((perm.size : Int) - (code : Int))
    for s in [0 : lens.size] do
      if lens[s]! == l then
        if l ≤ 10 then
          for i in [code <<< (10 - l) : min 1024 ((code + 1) <<< (10 - l))] do quick := quick.set! i (l + 32 * s)
        perm := perm.push s
        code := code + 1
    limit := limit.set! l (code <<< (20 - l))
  return { quick, limit, base, perm }

inductive Phase where
  | start
  /-- Before a block or the end of the stream. -/
  | block
  /-- Inside the data of a block. -/
  | data
  | done
  deriving Inhabited, BEq

structure Dec where
  buf : ByteArray := .empty
  /-- Position in `buf`, in bits. -/
  pos : Nat := 0
  phase : Phase := .start
  level : Nat := 9
  combined : UInt32 := 0
  crc : UInt32 := 0
  orig : Nat := 0
  randomised : Bool := false
  selectors : Array Nat := #[]
  tables : Array Huff := #[]
  /-- Codes of the bytes in use, most recent first. -/
  mtf : Array Nat := #[]
  eob : Nat := 0
  group : Nat := 0
  inGroup : Nat := 0
  run : Nat := 0
  weight : Nat := 1
  counts : Array Nat := #[]
  tt : Array Nat := #[]
  /-- Output not taken yet, from `outPos`. -/
  out : ByteArray := .empty
  outPos : Nat := 0
  deriving Inhabited

/-- Reading bits: `none` when there are not enough. -/
abbrev R := StateT Nat Option

@[inline] def word (b : ByteArray) (k : Nat) : Nat :=
  let g (i : Nat) : Nat := if h : i < b.size then b[i].toNat else 0
  (g k <<< 24) ||| (g (k + 1) <<< 16) ||| (g (k + 2) <<< 8) ||| g (k + 3)
def bits (b : ByteArray) (n : Nat) : R Nat := fun p =>
  if p + n > b.size * 8 then none else
    if n ≤ 24 then some (((word b (p / 8) <<< (p % 8)) &&& 0xFFFFFFFF) >>> (32 - n), p + n)
    else
      let hi := ((word b (p / 8) <<< (p % 8)) &&& 0xFFFFFFFF) >>> 16
      let q := p + 16
      some ((hi <<< (n - 16)) ||| (((word b (q / 8) <<< (q % 8)) &&& 0xFFFFFFFF) >>> (48 - n)), p + n)

/-- Symbol and length of its code, at a position; length 0 if there is none. -/
@[inline] def Huff.at (h : Huff) (b : ByteArray) (p : Nat) : Nat × Nat :=
  let w := ((word b (p / 8) <<< (p % 8)) &&& 0xFFFFFFFF) >>> 12
  let e := h.quick[w >>> 10]!
  if e != 0 then (e >>> 5, e &&& 31) else go w 11
where go (w l : Nat) : Nat × Nat :=
  if _ : l > 20 then (0, 0) else if w < h.limit[l]! then
    match h.perm[((w >>> (20 - l) : Nat) + h.base[l]!).toNat]? with | some s => (s, l) | none => (0, 0)
  else go w (l + 1)
termination_by 21 - l

/-- Header of a block, or `inr` for the CRC at the end of the stream. -/
def header (b : ByteArray) (level : Nat) : R (Except Unit (Dec ⊕ UInt32)) := do
  let m1 ← bits b 24
  let m2 ← bits b 24
  let crc ← bits b 32
  if m1 == 0x177245 && m2 == 0x385090 then return .ok (.inr crc.toUInt32)
  if !(m1 == 0x314159 && m2 == 0x265359) then return .error ()
  let randomised := (← bits b 1) == 1
  let orig ← bits b 24
  if orig > 10 + 100000 * level then return .error ()
  let used ← bits b 16
  let mut mtf := #[]
  for i in [0:16] do
    if used.testBit (15 - i) then
      let u ← bits b 16
      for j in [0:16] do if u.testBit (15 - j) then mtf := mtf.push (i * 16 + j)
  if mtf.isEmpty then return .error ()
  let nGroups ← bits b 3
  let nSel ← bits b 15
  if nGroups < 2 || nGroups > 6 || nSel < 1 then return .error ()
  let mut order := Array.range nGroups
  let mut selectors := #[]
  for i in [0:nSel] do
    let mut j := 0
    while (← bits b 1) == 1 do
      j := j + 1
      if j ≥ nGroups then return .error ()
    let s := order[j]!
    order := #[s] ++ order.extract 0 j ++ order.extract (j + 1) nGroups
    -- more selectors than a block can use are ignored
    if i < 18002 then selectors := selectors.push s
  let alpha := mtf.size + 2
  let mut tables := #[]
  for _ in [0:nGroups] do
    let mut cur ← bits b 5
    let mut lens := #[]
    for _ in [0:alpha] do
      repeat
        if cur < 1 || cur > 20 then return .error ()
        if (← bits b 1) == 0 then break
        cur := if (← bits b 1) == 0 then cur + 1 else cur - 1
      lens := lens.push cur
    tables := tables.push (Huff.of lens)
  return .ok (.inl { crc := crc.toUInt32, orig, randomised, mtf, selectors, tables, eob := mtf.size + 1 })

inductive Stop where | input | finished | bad deriving BEq, Inhabited

/-- Symbols of a block, up to its end or that of the input. -/
partial def symbols (d : Dec) (max : Nat) : Dec × Stop :=
  let b := d.buf
  let sels := d.selectors
  let tabs := d.tables
  let eob := d.eob
  let total := b.size * 8
  go b sels tabs eob total { d with buf := .empty, tt := #[], mtf := #[], counts := #[] } d.pos d.group d.inGroup d.run d.weight d.tt d.mtf d.counts
where
  go (b : ByteArray) (sels : Array Nat) (tabs : Array Huff) (eob total : Nat) (d : Dec) (pos group inGroup run weight : Nat) (tt mtf counts : Array Nat) : Dec × Stop :=
    let back (s : Stop) (_ : Unit) : Dec × Stop := ({ d with buf := b, pos, group, inGroup, run, weight, tt, mtf, counts }, s)
    let (group', inGroup') := if inGroup == 50 then (group + 1, 0) else (group, inGroup)
    if group' ≥ sels.size then back .bad () else
    let (s, l) := tabs[sels[group']!]!.at b pos
    if l == 0 then (if pos + 20 > total then back .input () else back .bad ())
    else if pos + l > total then back .input ()
    else
      let pos' := pos + l
      if s ≤ 1 then
        if weight > 2097152 then back .bad () else go b sels tabs eob total d pos' group' (inGroup' + 1) (run + weight * (s + 1)) (weight * 2) tt mtf counts
      else
        if tt.size + run > max then back .bad () else
        let c0 := mtf[0]!
        let (tt, counts) := if run == 0 then (tt, counts) else (fill tt c0 run, counts.modify c0 (· + run))
        if s == eob then
          ({ d with buf := b, pos := pos', group := group', inGroup := inGroup' + 1, run := 0, weight := 1, tt, mtf, counts }, .finished)
        else if tt.size ≥ max then ({ d with buf := b, tt, mtf, counts }, .bad)
        else
          let i := s - 1
          let c := mtf[i]!
          let mtf := (shift mtf i).set! 0 c
          go b sels tabs eob total d pos' group' (inGroup' + 1) 0 1 (tt.push c) mtf (counts.modify c (· + 1))
  fill (tt : Array Nat) (c n : Nat) : Array Nat := if n == 0 then tt else fill (tt.push c) c (n - 1)
  shift (a : Array Nat) (i : Nat) : Array Nat := if i == 0 then a else shift (a.set! i a[i - 1]!) (i - 1)

/-- Undoes the permutation of a block and its first run-length encoding. -/
partial def unsort (tt counts : Array Nat) (orig : Nat) : ByteArray × UInt32 := Id.run do
  let n := tt.size
  let mut start := counts
  let mut sum := 0
  for i in [0:256] do
    let c := start[i]!
    start := start.set! i sum
    sum := sum + c
  -- the byte, and above it the position of its successor
  let mut t := tt
  for i in [0:n] do
    let c := t[i]! &&& 0xFF
    let k := start[c]!
    start := start.set! c (k + 1)
    t := t.modify k (· ||| (i <<< 8))
  let p := t[orig]! >>> 8
  return go t n p 256 0 (ByteArray.emptyWithCapacity n) 0xFFFFFFFF
where
  go (t : Array Nat) (left p prev same : Nat) (out : ByteArray) (crc : UInt32) : ByteArray × UInt32 :=
    if left == 0 then (out, ~~~crc) else
      let e := t[p]!
      let c := e &&& 0xFF
      let p := e >>> 8
      if same == 4 then
        let (out, crc) := rep out crc prev.toUInt8 c
        go t (left - 1) p 256 0 out crc
      else go t (left - 1) p c (if c == prev then same + 1 else 1) (out.push c.toUInt8) (crcStep crc c.toUInt8)
  rep (out : ByteArray) (crc : UInt32) (c : UInt8) (n : Nat) : ByteArray × UInt32 := if n == 0 then (out, crc) else rep (out.push c) (crcStep crc c) c (n - 1)

/-- Decompress until `want` bytes are there, the stream ends (`finished`) or the input does. -/
partial def Dec.step (d : Dec) (want : Nat) : Dec × Stop :=
  if d.out.size - d.outPos ≥ want then (d, .input) else match d.phase with
  | .done => (d, .finished)
  | .start =>
    match (do let a ← bits d.buf 24; let l ← bits d.buf 8; return (a, l) : R (Nat × Nat)).run d.pos with
    | none =>
      -- wrong as soon as one byte is
      let magic := "BZh".toUTF8
      if (List.range (min 3 d.buf.size)).any fun i => d.buf[i]! != magic[i]! then (d, .bad) else (d, .input)
    | some ((a, l), pos) => if a != 0x425A68 || l < 49 || l > 57 then (d, .bad) else Dec.step { d with pos, level := l - 48, phase := .block } want
  | .block =>
    match (header d.buf d.level).run d.pos with
    | none =>
      match (do let a ← bits d.buf 8; return a : R Nat).run d.pos with
      | some (a, _) => if a != 0x31 && a != 0x17 then (d, .bad) else (d, .input)
      | none => (d, .input)
    | some (.error _, _) => (d, .bad)
    | some (.ok (.inr crc), pos) => if crc != d.combined then (d, .bad) else ({ d with pos, phase := .done }, .finished)
    | some (.ok (.inl h), pos) =>
      Dec.step { h with buf := d.buf, pos, phase := .data, level := d.level, combined := d.combined, counts := Array.replicate 256 0
                        out := d.out, outPos := d.outPos } want
  | .data =>
    let (d, s) := symbols d (100000 * d.level)
    match s with
    | .finished =>
      if d.orig ≥ d.tt.size || d.randomised then (d, .bad) else
        let (o, crc) := unsort d.tt d.counts d.orig
        if crc != d.crc then (d, .bad) else
          let rest := if d.outPos == d.out.size then o else d.out.extract d.outPos d.out.size ++ o
          Dec.step { d with tt := #[], counts := #[], tables := #[], selectors := #[], out := rest, outPos := 0, phase := .block
                            combined := ((d.combined <<< 1) ||| (d.combined >>> 31)) ^^^ crc } want
    | s => (d, s)

-- ============================================================
-- Compression
-- ============================================================

structure Bits where
  out : ByteArray := .empty
  cur : Nat := 0
  n : Nat := 0
  deriving Inhabited
partial def Bits.drain (out : ByteArray) (cur n : Nat) : Bits :=
  if n ≥ 8 then drain (out.push (cur >>> (n - 8)).toUInt8) (cur &&& ((1 <<< (n - 8)) - 1)) (n - 8) else { out, cur, n }
@[inline] def Bits.put (w : Bits) (n v : Nat) : Bits := Bits.drain w.out ((w.cur <<< n) ||| v) (w.n + n)

/-- Order of the rotations of a block, by sorting on ever longer prefixes. -/
partial def rotations (b : ByteArray) : Array Nat := Id.run do
  let n := b.size
  if n == 0 then return #[]
  let key (i : Nat) : Nat := b[i]!.toNat * 256 + b[if i + 1 == n then 0 else i + 1]!.toNat
  let mut cnt := Array.replicate 65537 0
  for i in [0:n] do cnt := cnt.modify (key i + 1) (· + 1)
  for i in [0:65536] do cnt := cnt.set! (i + 1) (cnt[i]! + cnt[i + 1]!)
  let mut sa := Array.replicate n 0
  -- rank of a rotation: where its group starts
  let mut rank := Array.replicate n 0
  for i in [0:n] do
    let k := key i
    rank := rank.set! i cnt[k]!
  let mut next := cnt
  for i in [0:n] do
    let k := key i
    let p := next[k]!
    next := next.set! k (p + 1)
    sa := sa.set! p i
  let mut h := 2
  let mut done := false
  while !done && h < n do
    -- rotations by their second halves, then stably by the first ones
    let mut at' := Array.replicate n 0
    let mut sb := Array.replicate n 0
    for j in [0:n] do
      let s := sa[j]!
      let i := if s ≥ h then s - h else s + n - h
      let g := rank[i]!
      let k := at'[g]!
      at' := at'.set! g (k + 1)
      sb := sb.set! (g + k) i
    let mut fresh := Array.replicate n 0
    let mut start := 0
    let mut groups := 0
    for j in [0:n] do
      let i := sb[j]!
      let same := j > 0 && (let p := sb[j - 1]!
        rank[p]! == rank[i]! && rank[if p + h ≥ n then p + h - n else p + h]! == rank[if i + h ≥ n then i + h - n else i + h]!)
      if !same then
        start := j
        groups := groups + 1
      fresh := fresh.set! i start
    sa := sb
    rank := fresh
    if groups == n then done := true
    h := h * 2
  return sa

/-- Lengths of a Huffman code, at most 17. -/
partial def codeLens (freq : Array Nat) : Array Nat := go (#[0] ++ freq.map fun f => (max f 1) <<< 8)
where
  up (heap w : Array Nat) (z t : Nat) : Array Nat :=
    if w[t]! < w[heap[z / 2]!]! then up (heap.set! z heap[z / 2]!) w (z / 2) t else heap.set! z t
  down (heap w : Array Nat) (n z t : Nat) : Array Nat :=
    let y := 2 * z
    if y > n then heap.set! z t else
      let y := if y < n && w[heap[y + 1]!]! < w[heap[y]!]! then y + 1 else y
      if w[t]! < w[heap[y]!]! then heap.set! z t else down (heap.set! z heap[y]!) w n y t
  go (weight : Array Nat) : Array Nat := Id.run do
    let n := freq.size
    let mut w := weight
    let mut heap := Array.replicate (n + 2) 0
    let mut parent := Array.replicate (2 * n + 2) 0
    let mut size := 0
    for i in [1 : n + 1] do
      size := size + 1
      heap := up heap w size i
    let mut nodes := n
    while size > 1 do
      let a := heap[1]!
      heap := down heap w (size - 1) 1 heap[size]!
      size := size - 1
      let b := heap[1]!
      heap := down heap w (size - 1) 1 heap[size]!
      size := size - 1
      nodes := nodes + 1
      parent := (parent.set! a nodes).set! b nodes
      let (x, y) := (w[a]!, w[b]!)
      w := w.push (((x >>> 8) + (y >>> 8)) <<< 8 ||| (1 + max (x &&& 0xFF) (y &&& 0xFF)))
      size := size + 1
      heap := up heap w size nodes
    let mut lens := #[]
    for i in [1 : n + 1] do
      let mut j := 0
      let mut k := i
      while parent[k]! != 0 do
        k := parent[k]!
        j := j + 1
      lens := lens.push j
    if lens.any (· > 17) then return go (weight.mapIdx fun i x => if i == 0 then 0 else (1 + (x >>> 8) / 2) <<< 8)
    return lens

structure Enc where
  level : Nat := 9
  w : Bits := {}
  block : ByteArray := .empty
  used : Array Bool := Array.replicate 256 false
  crc : UInt32 := 0xFFFFFFFF
  combined : UInt32 := 0
  /-- Pending run: its byte (256: none) and length. -/
  ch : Nat := 256
  run : Nat := 0
  first : Bool := true
  deriving Inhabited

def Enc.pair (e : Enc) : Enc := Id.run do
  if e.ch == 256 then return e
  let c := e.ch.toUInt8
  let mut crc := e.crc
  for _ in [0 : e.run] do crc := crcStep crc c
  let mut b := e.block
  for _ in [0 : min e.run 4] do b := b.push c
  let mut used := e.used.set! e.ch true
  if e.run ≥ 4 then
    b := b.push (e.run - 4).toUInt8
    used := used.set! (e.run - 4) true
  return { e with crc, block := b, used }

/-- Move-to-front codes with runs of zeros. -/
partial def mtfCodes (b : ByteArray) (sa : Array Nat) (used : Array Bool) : Array Nat × Array Nat × Nat := Id.run do
  let mut map := Array.replicate 256 0
  let mut n := 0
  for i in [0:256] do if used[i]! then map := map.set! i n; n := n + 1
  let eob := n + 1
  let mut yy := Array.range n
  let mut out := Array.mkEmpty (b.size + 1)
  let mut freq := Array.replicate (n + 2) 0
  let mut pend := 0
  for s in sa do
    let c := map[b[if s == 0 then b.size - 1 else s - 1]!.toNat]!
    if yy[0]! == c then pend := pend + 1
    else
      (out, freq) := zeros out freq pend
      pend := 0
      let mut prev := yy[0]!
      let mut j := 0
      yy := yy.set! 0 c
      while prev != c do
        j := j + 1
        let t := yy[j]!
        yy := yy.set! j prev
        prev := t
      out := out.push (j + 1)
      freq := freq.modify (j + 1) (· + 1)
  (out, freq) := zeros out freq pend
  return (out.push eob, freq.modify eob (· + 1), n)
where zeros (out freq : Array Nat) (p : Nat) : Array Nat × Array Nat :=
  if p == 0 then (out, freq) else
    let s := if p % 2 == 1 then 0 else 1
    zeros (out.push s) (freq.modify s (· + 1)) ((p - 1) / 2)

def sendCodes (w : Bits) (mtfv freq : Array Nat) (nInUse : Nat) (used : Array Bool) : Bits := Id.run do
  let alpha := nInUse + 2
  let n := mtfv.size
  let nGroups := if n < 200 then 2 else if n < 600 then 3 else if n < 1200 then 4 else if n < 2400 then 5 else 6
  let mut lens : Array (Array Nat) := Array.replicate nGroups #[]
  let mut rem := n
  let mut gs := 0
  for q in [0:nGroups] do
    let part := nGroups - q
    let target := rem / part
    -- `ge` is one past the last symbol
    let mut ge := gs
    let mut a := 0
    while a < target && ge < alpha do
      a := a + freq[ge]!
      ge := ge + 1
    if ge > gs + 1 && part != nGroups && part != 1 && (nGroups - part) % 2 == 1 then
      ge := ge - 1
      a := a - freq[ge]!
    lens := lens.set! (part - 1) ((Array.range alpha).map fun v => if v ≥ gs && v < ge then 0 else 15)
    gs := ge
    rem := rem - a
  let mut sel : Array Nat := #[]
  for _ in [0:4] do
    let mut rfreq := Array.replicate nGroups (Array.replicate alpha 0)
    sel := #[]
    let mut g := 0
    while g < n do
      let e := min (g + 50) n
      let mut best := 0
      let mut bc := 999999999
      for t in [0:nGroups] do
        let l := lens[t]!
        let mut c := 0
        for i in [g:e] do c := c + l[mtfv[i]!]!
        if c < bc then bc := c; best := t
      sel := sel.push best
      let mut f := rfreq[best]!
      rfreq := rfreq.set! best #[]
      for i in [g:e] do f := f.modify mtfv[i]! (· + 1)
      rfreq := rfreq.set! best f
      g := e
    lens := rfreq.map codeLens
  let mut w := w
  let half (i : Nat) : Nat := (List.range 16).foldl (fun v j => v * 2 + (if used[i * 16 + j]! then 1 else 0)) 0
  w := w.put 16 ((List.range 16).foldl (fun v i => v * 2 + (if half i != 0 then 1 else 0)) 0)
  for i in [0:16] do if half i != 0 then w := w.put 16 (half i)
  w := (w.put 3 nGroups).put 15 sel.size
  let mut order := Array.range nGroups
  for s in sel do
    let j := (order.idxOf? s).getD 0
    order := #[s] ++ order.extract 0 j ++ order.extract (j + 1) nGroups
    w := w.put (j + 1) ((1 <<< (j + 1)) - 2)
  let mut codes : Array (Array Nat) := #[]
  for l in lens do
    let mut cur := l[0]!
    w := w.put 5 cur
    for x in l do
      while cur < x do w := w.put 2 2; cur := cur + 1
      while cur > x do w := w.put 2 3; cur := cur - 1
      w := w.put 1 0
    let mut code := Array.replicate alpha 0
    let mut v := 0
    for k in [1:21] do
      for i in [0:alpha] do if l[i]! == k then code := code.set! i v; v := v + 1
      v := v * 2
    codes := codes.push code
  for s in sel, k in [0 : sel.size] do
    let l := lens[s]!
    let c := codes[s]!
    for i in [k * 50 : min n (k * 50 + 50)] do
      let m := mtfv[i]!
      w := w.put l[m]! c[m]!
  return w

/-- Writes the block, and the end of the stream after the last one. -/
def Enc.flushBlock (e : Enc) (last : Bool) : Enc := Id.run do
  let mut w := e.w
  if e.first then w := (((w.put 8 0x42).put 8 0x5A).put 8 0x68).put 8 (48 + e.level)
  let mut combined := e.combined
  if !e.block.isEmpty then
    let crc := ~~~e.crc
    combined := ((combined <<< 1) ||| (combined >>> 31)) ^^^ crc
    let sa := rotations e.block
    let orig := (sa.idxOf? 0).getD 0
    w := ((((w.put 24 0x314159).put 24 0x265359).put 16 (crc >>> 16).toNat).put 16 (crc &&& 0xFFFF).toNat).put 1 0
    w := w.put 24 orig
    let (v, f, n) := mtfCodes e.block sa e.used
    w := sendCodes w v f n e.used
  if last then
    w := (((w.put 24 0x177245).put 24 0x385090).put 16 (combined >>> 16).toNat).put 16 (combined &&& 0xFFFF).toNat
    if w.n > 0 then w := w.put (8 - w.n) 0
  return { e with w, combined, block := .empty, used := Array.replicate 256 false, crc := 0xFFFFFFFF, first := false }

partial def Enc.add (e : Enc) (b : ByteArray) (i : Nat := 0) : Enc :=
  if e.block.size ≥ 100000 * e.level - 19 then Enc.add (e.flushBlock false) b i
  else if i ≥ b.size then e
  else
    let c := b[i]!.toNat
    if c != e.ch || e.run == 255 then
      let e := e.pair
      Enc.add { e with ch := c, run := 1 } b (i + 1)
    else Enc.add { e with run := e.run + 1 } b (i + 1)

def Enc.finish (e : Enc) : Enc := ({ e.pair with ch := 256, run := 0 } : Enc).flushBlock true

end LeanPython.VM.Bz2
