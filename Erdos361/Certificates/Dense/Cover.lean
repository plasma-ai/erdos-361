module

public import Erdos361.Certificates.Dense.Supports
public import Mathlib.Order.Interval.Finset.Nat
import Erdos361.Certificates.Dense.Order11
import Erdos361.Certificates.Dense.Order22
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.NormNum

/-!
# The dense-prefix supports of orders 11 and 22 are capped

Every admissible support of order 11 and target 1, or of order 22 and target 2,
is one of the two exceptional supports or has normalized
prefix mass at most `B = 3/56` at the join `S = 921/3080`. The 22 and 1426 supports,
counting the empty one, and their word multipliers are the data of `Order11` and `Order22`.
The width inequalities `WidthsHold` enter `denseCap_cover` as the hypothesis inside
`DenseCap`. For the exceptional supports, `exceptional_cap` compares the bound
`(3 S - 3/10 - A₀) / 11` with `B`.
-/

@[expose] public section

namespace Erdos361.Certificates.Dense

/-- Every admissible support of order 11 and target 1, or of order 22 and target 2, with
labels in `(0, d)` is exceptional or has normalized prefix mass at most `B`. -/
theorem denseCap_cover {d b : ℕ} (hdb : d = 11 ∧ b = 1 ∨ d = 22 ∧ b = 2) {E : Finset ℕ}
    (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E) :
    Exceptional d E ∨ DenseCap d b E := by
  by_cases hex : Exceptional d E
  · exact Or.inl hex
  right
  rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact denseCap_of_levels (Or.inl rfl) levels11 rfl levels11_grow levels11_ok hE hadm hex
  · exact denseCap_of_levels (Or.inr rfl) levels22 rfl levels22_grow levels22_ok hE hadm hex

/-- The bound `(3 S - 3/10 - A₀) / 11` of the two exceptional supports is below
`B`. -/
theorem exceptional_cap : (3 * anchor - 3 / 10 - zeroLoss) / 11 < benchmark := by
  norm_num [anchor, zeroLoss, benchmark]

end Erdos361.Certificates.Dense
