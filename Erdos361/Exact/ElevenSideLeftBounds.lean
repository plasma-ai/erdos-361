module

public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.UpperBound.Rows.Row20.Main
import all Erdos361.UpperBound.Rows.Row20.DensePhysical
import Erdos361.Certificates.T6Dense.Ramp
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse prefixes on the open order-eleven interval below three tenths

At a positive minimum scale, the zero class loses mass in either
of the order-eleven and order-22 alternatives. The inherited bound
is already strict in the interior of the interval.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The anchor excess, sparse-prefix bound and upper bound on the
minimum scale that enter the three smaller-scale comparisons. -/
theorem eleven_side_left_bounds (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10) (hm : P s = (3 * s - 3 / 10) / 11)
    (ha : 0 < a) :
    benchmark < P anchor ∧ (∀ t, 1 / 30 ≤ t → t ≤ s → P t ≤ sparseScore t) ∧
      a ≤ highStart := by
  have hclip : benchmark + max 0 (s - anchor) < P s := by
    rw [add_max, add_zero, max_lt_iff]
    unfold benchmark anchor
    constructor <;> linarith
  have hex : benchmark < P anchor := by
    rcases le_total anchor s with h | h
    · rw [max_eq_right (sub_nonneg.mpr h)] at hclip
      linarith [Shared.profile_sub_le hP.toIsProfile h]
    · rw [max_eq_left (sub_nonpos.mpr h), add_zero] at hclip
      exact hclip.trans_le (Shared.profile_monotone hP.toIsProfile h)
  refine ⟨hex, ?_, ?_⟩
  · intro t ht₀ ht₁
    apply le_of_not_gt
    intro hbig
    have hmin : 0 < min a s := lt_min ha (by linarith)
    rcases Row20.dense_profile_alternatives hP hl.le hu.le (hS.mono fun _ h => h.1)
      ht₀ ht₁ hbig with h | h | ⟨E, w, hE, hadm, hw, hbound⟩
    · exact hclip.not_ge h
    · unfold ramp at h
      linarith
    · have hc := Certificates.T6Dense.ramp_width (Or.inr ⟨rfl, rfl⟩) hE hadm
        (by simp [Certificates.Dense.Exceptional]) hw hl.le hu.le
      norm_num at hc
      linarith [hbound (min a s) le_rfl]
  · by_contra! hc
    rcases le_total a exteriorStart with hd | hd
    · have hhigh := A15.highScaleBound
      exact hex.not_ge (ScaledPrefixBound.profile_le hhigh hP hS hc.le hd)
    rcases le_total a anchor with he | he
    · have htail := anchor_exterior lowerExterior A15.doubledGate
      exact hex.not_ge (htail.profile_le hP hS hd he)
    rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale anchor he] at hex
    norm_num [benchmark] at hex

end Erdos361.Reciprocal
