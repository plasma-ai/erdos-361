module

public import Erdos361.Certificates.T6Dense.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The single join objective for inherited dense supports -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- The actual counting cutoff of the inherited dense supports only has to be checked at the
join. The normalized width score rises with the cutoff, at a rate of at most one. -/
theorem clipped_width_of_anchor {d : ℕ} {E : Finset ℕ} {w : ℕ → ℝ} {s : ℝ}
    (hd : 0 < d) (hE : E ⊆ Finset.Ioo 0 d)
    (hanchor : ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r) :
    ((E.card : ℝ) + 1) * s ≤
      d * ((benchmark : ℝ) + max 0 (s - anchor)) + ∑ r ∈ E, w r := by
  have hcard := Finset.card_le_card hE
  rw [Nat.card_Ioo] at hcard
  have hcard' : E.card + 1 ≤ d := by omega
  have hrank : (E.card : ℝ) + 1 ≤ d := by exact_mod_cast hcard'
  by_cases hs : s ≤ (anchor : ℝ)
  · rw [max_eq_left (sub_nonpos.mpr hs), add_zero]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans hanchor
  · have hdelta : 0 ≤ s - (anchor : ℝ) := sub_nonneg.mpr (le_of_not_ge hs)
    rw [max_eq_right hdelta]
    have hshift := mul_le_mul_of_nonneg_right hrank hdelta
    linarith

end Erdos361.Certificates.T6Dense
