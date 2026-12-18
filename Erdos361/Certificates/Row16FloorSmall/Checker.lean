module

public import Erdos361.Certificates.Row17Dense.Checker

/-! # Closed-level checker for small saturated orders in the floor-rounded strip -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorSmall

open Row17Dense.Kernel (level)

/-- An arity-`h` repeated companion reaches the target with one tail label. -/
def tailHit (d b : ℕ) (E : List ℕ) (r h : ℕ) : Bool :=
  (0 :: E).any fun c => (c + h * r) % d == b

/-- Labels with a first hit at two copies. -/
def nearLabels (d b : ℕ) (E : List ℕ) : List ℕ :=
  (List.range' 1 (d - 1)).filter fun r => !(tailHit d b E r 1) && tailHit d b E r 2

/-- Labels which survive the first two tail hit tests. -/
def rareLabels (d b : ℕ) (E : List ℕ) : List ℕ :=
  (List.range' 1 (d - 1)).filter fun r => !(tailHit d b E r 1) && !(tailHit d b E r 2)

/-- A surviving label has a tail hit by four and a direct hit at arity four, five or six. -/
def rareOK (d b : ℕ) (E : List ℕ) (r : ℕ) : Bool :=
  ([3, 4] : List ℕ).any (tailHit d b E r) &&
    ([4, 5, 6] : List ℕ).any (fun h => h * r % d == b)

/-- Bounds at one saturated support, with witnesses verified directly by residue arithmetic. -/
def supportOK (d b : ℕ) (E : List ℕ) : Bool :=
  ((nearLabels d b E).length ≤ 4) && ((rareLabels d b E).length ≤ 1) &&
    (rareLabels d b E).all (rareOK d b E)

/-- Check the entire closed level and its recorded cardinality. -/
def targetOK (d b count : ℕ) : Bool :=
  let E := level d b ((d - 3) / 2)
  (E.length == count) && E.all (supportOK d b)

end Erdos361.Certificates.Row16FloorSmall
