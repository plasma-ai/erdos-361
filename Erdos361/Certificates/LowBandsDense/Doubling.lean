module

public import Erdos361.Certificates.LowBandsDense.Tree

/-! # Packing checks with the doubling condition on dense labels -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Kernel

open Dense.Kernel (mem)

/-- A dense label can occur only if its double belongs to the support. -/
def doubleLabels (d : ℕ) (A : List ℕ) : List ℕ :=
  A.filter fun r => mem (Nat.mod (Nat.add r r) d) A

/-- Check each LP on the subsets of the labels whose doubles are occupied. -/
def checkDoubles (d b tn td cn cd : ℕ) : List (List ℕ × Option ℕ) → List (List Branch) → Bool
  | [], [] => true
  | (E, c) :: ps, brs :: rest =>
    branchesOK d b tn td cn cd (0 :: E) c (subsets (doubleLabels d (0 :: E))) brs &&
      checkDoubles d b tn td cn cd ps rest
  | _, _ => false

end Erdos361.Certificates.LowBandsDense.Kernel
