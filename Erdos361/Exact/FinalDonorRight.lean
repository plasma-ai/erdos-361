module

public import Erdos361.Exact.FinalDonorLarge
import Erdos361.Exact.FinalDonorUpper
import Mathlib.Tactic.Linarith

/-! # The right part of O2 at the second switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- On the right part of O2, equality fills the first order-nine band. -/
theorem final_donor_right (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (ha₁ : 2 / 21 < a) (ha₂ : a ≤ 16 / 147) (hcap : WindowPairCap P a) :
    a = 1 / 10 ∧ P (1 / 9) - P (1 / 10) = 1 / 90 := by
  rcases lt_or_ge (37 / 84 - 4 * a) (8 * P (37 / 84 - 3 * a)) with h | h
  · exact final_donor_right_large hP hclass hm.ge ha₁ ha₂ hcap h
  have ha := final_small_donor_scale hP hclass ha₁ ha₂ hm.ge h
  exact (final_donor_upper hP hclass hm ha ha₂ (by linarith)).elim


end Erdos361.Reciprocal
