module

public import Erdos361.Certificates.T6TripledWidths.PrimeNormalization
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Complete coverage of tripled cores at order 19 -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T6TripledWidths

/-- Every rank-six core containing zero and omitting one in its triple is recorded. -/
theorem level19_covered : levelCovered 19 1 5 = true := by decide +kernel

/-- Every rank-six core at order 19 maps to the checked list for its nonzero omitted target. -/
theorem cover19 {C : Finset (ZMod 19)} (hcard : C.card = 6) (hzero : 0 ∈ C)
    {b : ZMod 19} (hb : b ≠ 0) (hmiss : b ∉ (C + C) + C) :
    ∃ l : List ℕ, l.toFinset = C.image (fun x => (b⁻¹ * x).val) ∧ ⟨19, 1, l⟩ ∈ knownKeys := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact coverPrimeOfNonzeroTarget level19_covered hb hcard hzero hmiss

end Erdos361.Certificates.T6TripledWidths
