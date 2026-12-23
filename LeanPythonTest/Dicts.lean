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
  let d := hs.foldl (fun (d : Dict) h => add (d.eraseAt ((d.entries.findIdx? fun e => e.h == h && !(e.k matches .unbound)).getD 0)) h) (fill hs)
  d.live == 1000 && cost d hs ≤ 6

end LeanPythonTest.Dicts
