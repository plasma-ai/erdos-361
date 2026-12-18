module

public import Erdos361.Certificates.T6TripledWidths.PrimeNormalization
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Complete coverage of tripled cores at order 13 -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T6TripledWidths

/-- Every rank-four core containing zero and omitting one in its triple is recorded. -/
theorem level13_covered : levelCovered 13 1 3 = true := by decide +kernel

/-- The complete search at order 13 covers every actual quotient core with this target. -/
theorem cover13 {C : Finset (ZMod 13)} (hcard : C.card = 4) (hzero : 0 ∈ C)
    (hmiss : (1 : ZMod 13) ∉ (C + C) + C) :
    ∃ l : List ℕ, l.toFinset = C.image ZMod.val ∧ ⟨13, 1, l⟩ ∈ knownKeys :=
  coverZMod level13_covered hcard hzero hmiss

/-- Every rank-four core at order 13 maps to the checked list for its nonzero omitted target. -/
theorem cover13_of_nonzero {C : Finset (ZMod 13)} (hcard : C.card = 4) (hzero : 0 ∈ C)
    {b : ZMod 13} (hb : b ≠ 0) (hmiss : b ∉ (C + C) + C) :
    ∃ l : List ℕ, l.toFinset = C.image (fun x => (b⁻¹ * x).val) ∧ ⟨13, 1, l⟩ ∈ knownKeys := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact coverPrimeOfNonzeroTarget level13_covered hb hcard hzero hmiss

end Erdos361.Certificates.T6TripledWidths
