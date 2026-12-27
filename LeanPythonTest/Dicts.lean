import LeanPython.VM.Value

/- The slots of a dict must stay scattered: with keys whose hashes follow each other, or differ by a power of two,
operations once read thousands of slots. What is checked is the number of slots read, not a time. -/

set_option autoImplicit false

namespace LeanPythonTest.Dicts
open LeanPython.VM

def add (d : Dict) (h : UInt64) : Dict := d.push h .none .none
def fill (hs : Array UInt64) : Dict := hs.foldl add .empty

/-- Slots read per operation, on average, over these hashes. -/
def cost (d : Dict) (hs : Array UInt64) : Nat := hs.foldl (fun n h => n + d.steps h) 0 / hs.size

def N := 5000
def ints (from_ : Nat) (step : Nat := 1) : Array UInt64 := (Array.range N).map fun i => hashInt (from_ + i * step : Nat)

-- two runs of integers that the lowest bits do not tell apart, and keys that are absent
#guard cost (fill (ints 0 ++ ints (1 <<< 20))) (ints (1 <<< 20)) ≤ 4
#guard cost (fill (ints 0)) (ints (1 <<< 20)) ≤ 4
#guard cost (fill (ints 0)) (ints (1 <<< 40)) ≤ 4
-- multiples of a power of two, pairs packed in an integer, floats
#guard cost (fill (ints 0 4096)) (ints 0 4096) ≤ 4
#guard
  let hs := (Array.range N).map fun i => hashInt ((i / 70) <<< 20 ||| i % 70 : Nat)
  cost (fill hs) hs ≤ 4
#guard
  let hs := (Array.range N).map fun i => hashFloat (i.toFloat / 1024)
  cost (fill hs) hs ≤ 4
-- each key deleted then inserted again: the slot of the erased entry serves again
#guard
  let hs := (ints 0).extract 0 1000
  let d := hs.foldl (fun (d : Dict) h => add (d.eraseAt (((Array.range d.size).findIdx? fun i => let e := d.at! i; e.h == h && !(e.k matches .unbound)).getD 0)) h) (fill hs)
  d.live == 1000 && cost d hs ≤ 6
-- a dict one key short of a new table, where one goes each time another comes: a table lasts for many of them
#guard
  let (d, tables) := (Array.range 2000).foldl (init := (fill (ints 0 |>.extract 0 4095), 0)) fun (d, n) i =>
    let d := d.eraseAt (((Array.range d.size).findIdx? fun i => let e := d.at! i; !(e.k matches .unbound)).getD 0)
    let size := d.size
    let d := add d (hashInt (100000 + i : Nat))
    (d, if d.size > size then n else n + 1)
  d.live == 4095 && tables ≤ 2

/-- Dicts that go on from the same one, with names: each must keep its own keys, whatever the others add in the places that they have in common. -/
def apart (n turns : Nat) : Bool := Id.run do
  let name (k : Nat) := s!"n{k}"
  let mut ds : Array (Dict × Array Nat) := Array.replicate 6 (Dict.empty, #[])
  let mut seed := 4711
  for _ in [0:turns] do
    seed := (seed * 1103515245 + 12345) % 2147483648
    let r := seed / 65536
    let (d, l) := ds[r % 6]!
    let k := r / 6 % n
    -- often the next one in order, as in instances of one class
    let k := if r % 7 < 4 then l.size % n else k
    if r % 31 == 0 then ds := ds.set! (r / 31 % 6) (d.copy, l)
    else if l.contains k then
      ds := if r % 7 == 5 then ds.set! (r % 6) (d.eraseStr (name k), l.filter (· != k)) else ds.set! (r % 6) (d.setStr (name k) (.int k), l)
    else ds := ds.set! (r % 6) (d.push (hashStr (name k)) (mkText (name k)) (.int k), l.push k)
    for (d, l) in ds do
      if d.live != l.size || d.items.size != l.size then return false
      if !(d.items.zip l).all fun ((k, v), j) => match k, v with | .str s, .int i => s == name j && i == j | _, _ => false then return false
      if !(List.range n).all fun j => (d.getStr? (name j)).isSome == l.contains j then return false
  return true
#guard apart 6 3000
#guard apart 14 3000
#guard apart 40 3000

/-- Keys that come and go in an order drawn at random, among `n` whose hashes are multiples of `step`; the dict must have the ones that a plain list has, in
the same order. What a copy made on the way holds must not change. -/
def agrees (n step turns : Nat) : Bool := Id.run do
  let hash (k : Nat) : UInt64 := (k * step).toUInt64
  let key (k : Nat) : Value := .int k
  let has (d : Dict) (l : Array Nat) := d.live == l.size && d.keys.size == l.size && (Array.range n).all fun k => d.hasHash (hash k) == l.contains k
  let same (d : Dict) (l : Array Nat) := has d l && (d.keys.zip l).all fun (v, k) => match v with | .int j => j == k | _ => false
  let mut d := Dict.empty
  let mut l : Array Nat := #[]
  let mut copy := (d, l)
  let mut seed := 12345
  for t in [0:turns] do
    seed := (seed * 1103515245 + 12345) % 2147483648
    let k := seed / 65536 % n
    if l.contains k then
      d := d.eraseAt (((Array.range d.size).findIdx? fun i => let e := d.at! i; e.h == hash k && !(e.k matches .unbound)).getD 0)
      l := l.filter (· != k)
    else
      d := d.push (hash k) (key k) .none
      l := l.push k
    if t % 97 == 0 then
      if !same copy.1 copy.2 then return false
      copy := (d.copy, l)
  return same d l && same copy.1 copy.2

#guard agrees 12 1 2000
#guard agrees 40 1 3000
#guard agrees 300 (1 <<< 32) 6000
#guard agrees 300 0x100000001 6000

end LeanPythonTest.Dicts
