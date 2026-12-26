import LeanPython.VM.Gc

/- Where the tables of the collector look for an address first. A bit of the place that is the same for all addresses halves the table, and six of them made a
collection of 17 million objects endless. -/

set_option autoImplicit false

namespace LeanPythonTest.Places
open LeanPython.VM

/-- Is the bit `b` of the place set for a quarter to three quarters of 4096 addresses at this distance? -/
def spread (step b : Nat) : Bool :=
  let n := (List.range 4096).countP fun i => ((Gc.scatter (0x20000000000 + i * step).toUSize).toNat >>> b) % 2 == 1
  1024 ≤ n && n ≤ 3072

-- tables of up to 2^32 places
#guard [16, 32, 48, 64, 96, 4096].all fun step => (List.range 32).all (spread step ·)

end LeanPythonTest.Places
