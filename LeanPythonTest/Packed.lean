import LeanPython.VM.Code
-- Texts that are packed come back as they were
set_option autoImplicit false
open LeanPython.VM

def back (s : String) : Bool := let t := unpackText (packText s); t == s && t.length == s.length && t.utf8ByteSize == s.utf8ByteSize

/-- A text of `n` pieces, of `k` kinds of characters, some copied from what was there `far` characters before. -/
def mixed (seed n k far : Nat) : String := Id.run do
  let mut x := seed * 7919 + 1
  let mut a : Array Char := #[]
  for _ in [0:n] do
    x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    let r := x >>> 40
    if r % 3 == 0 && a.size > 0 then
      let d := 1 + (r / 3) % (min far a.size)
      for _ in [0:(r / 7) % (if r % 50 == 0 then 1200 else 40)] do a := a.push a[a.size - d]!
    else for i in [0:1 + (if r % 60 == 0 then 700 else r % 9)] do
      x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
      a := a.push (if k > 200 && (x >>> 50) % 5 == 0 then #['é', '€', '😀', '\x00', '中'][i % 5]! else Char.ofNat (32 + (x >>> 45) % (min k 90)))
  return String.ofList a.toList

#guard ["", "a", "é", "\x00", "ab\nab\nab\nab\n", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"].all back
#guard (List.range 40).all fun n => back ("".pushn 'x' n) && back (mixed n n 3 5) && back ("".pushn 'x' (n + 250) ++ "y") && back (String.join (List.replicate n "0123456789abcde"))
#guard (List.range 60).all fun i => back (mixed i (20 + i * 7) (if i % 3 == 0 then 255 else 2 + i % 40) (1 + i * i * 9))
-- copies at the limits of a distance of 2 bytes
#guard [65530, 65534, 65535, 65536, 65537, 65540, 70000, 131072].all fun n => back ("the first words" ++ "".pushn '.' (n - 15) ++ "the first words" ++ mixed n 40 80 50)
#guard back (mixed 5 60000 60 100000)
-- a source takes less than half of its size
#guard let s := String.join ((List.range 400).map fun i => s!"    def method_{i}(self, name, value={i}):\n        return self.call(name, value)\n"); (packText s).size * 2 < s.utf8ByteSize
