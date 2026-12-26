import LeanPython.VM.Gc

/- Where the tables of the collector look for an address first. A bit of the place that is the same for all addresses halves the table, and six of them made a
collection of 17 million objects endless. -/

set_option autoImplicit false

namespace LeanPythonTest.Places
open LeanPython.VM

/-- In a table of 2^`k` places, is the bit `b` of the place set for a quarter to three quarters of 4096 addresses at this distance? -/
def spread (k step b : Nat) : Bool :=
  let mask : USize := (2 ^ k - 1).toUSize
  let n := (List.range 4096).countP fun i => ((Gc.scatter mask (0x20000000000 + i * step).toUSize &&& mask).toNat >>> b) % 2 == 1
  1024 ≤ n && n ≤ 3072

#guard [10, 24, 25, 32, 33, 40].all fun k => [16, 32, 48, 64, 96, 4096].all fun step => (List.range k).all (spread k step ·)

end LeanPythonTest.Places
