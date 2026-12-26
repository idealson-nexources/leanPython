import LeanPython.VM.Order

/- The order of finalizers, on small graphs whose order CPython gives. -/

set_option autoImplicit false

namespace LeanPythonTest.Order
open LeanPython.VM.Order

def graph (kids : Array (Array Nat)) : Graph := kids.foldl (fun g k => { starts := g.starts.push (g.kids.size + k.size), kids := g.kids ++ k }) {}
def nodes (g : Graph) (items : Array (Nat × Nat × Nat × Nat)) (fresh : Bool := true) : Array Nat :=
  (order g (items.map fun (node, made, met, file) => { node, made, met, file }) fresh).map (·.node)

/-- Three objects, each of which leads to the next one. -/
def ring := graph #[#[1], #[2], #[0]]
#guard nodes ring #[(2, 3, 0, 0), (0, 1, 0, 0), (1, 2, 0, 0)] == #[0, 1, 2]
#guard nodes ring #[(0, 3, 0, 0), (1, 2, 0, 0), (2, 1, 0, 0)] == #[2, 1, 0]
-- the first one was held while a collection passed
#guard nodes ring #[(0, 3, 1, 0), (1, 2, 2, 0), (2, 1, 3, 0)] == #[0, 1, 2]
-- one may have passed: what holds comes first
#guard nodes (graph #[#[1], #[]]) #[(1, 1, 0, 0), (0, 2, 0, 0)] == #[1, 0]
#guard nodes (graph #[#[1], #[]]) #[(1, 1, 0, 0), (0, 2, 0, 0)] (fresh := false) == #[0, 1]

/-- An object (0) that leads to itself, to a file of text (1), and through a list (4) to its buffer (2) and to that of the system (3). -/
def file := graph #[#[0, 1, 4], #[2], #[3], #[], #[3, 2]]
#guard nodes file #[(0, 1, 0, 0), (3, 2, 0, 3), (2, 3, 0, 2), (1, 4, 0, 1)] == #[0, 1, 2, 3]
#guard nodes file #[(0, 1, 1, 0), (3, 2, 4, 3), (2, 3, 3, 2), (1, 4, 2, 1)] == #[0, 1, 2, 3]

/-- Every item comes once, whatever refers to what. -/
def all (n k : Nat) (fresh : Bool) : Bool :=
  let g := graph ((Array.range n).map fun i => #[(i * k + 1) % n, (i * i + k) % n])
  let items := (Array.range n).map fun i => { node := i, made := (i * 7) % n, met := if i % 3 == 0 then 0 else (i * 5) % n + 1, file := if i % 5 < 2 then i % 4 else 0 : Item }
  ((order g items fresh).map (·.node)).qsort (· < ·) == Array.range n
#guard (List.range 40).all fun n => (List.range 9).all fun k => all (n + 1) k true && all (n + 1) k false

end LeanPythonTest.Order
