module

public import Erdos361.Certificates.Row17Dense.Checker

/-! # Integer cost tests at thirteen thirty-sixths -/

@[expose] public section

namespace Erdos361.Reciprocal.SevenRight

/-- A repeated label reaching the target in `k` slots costs at least
`⌊36/k⌋` in units of one thirty-sixth. -/
def cost (d b r : ℕ) : ℕ :=
  match Certificates.Dense.Kernel.firstHit d b r with
  | none => 0
  | some k => 36 / k

/-- Reject if the sum of the costs exceeds the budget or a pair outside
the support cannot reach the cutoff even with all the spare cost.
A repeated label may use the same spare cost twice. -/
def reject (d b : ℕ) (E : List ℕ) : Bool :=
  let c := cost d b
  let total := 13 * (E.length + 1)
  let bound := 3 * d + (E.map c).sum
  decide (total < bound) || E.any fun i => E.any fun j =>
    !Certificates.Dense.Kernel.mem ((i + j) % d) (0 :: E) &&
      (if i = j then decide (c i + c j + 2 * total < 13 + 2 * bound)
       else decide (c i + c j + total < 13 + bound))

end Erdos361.Reciprocal.SevenRight
