module

public import Erdos361.Exact.SevenEarlyData
import Erdos361.UpperBound.Anchors.A10.P8Power
import all Erdos361.UpperBound.Rows.Row16.R40Large
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large minima on the order-seven ramp below eight twenty-sevenths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A minimum at least one fifth puts the entire prefix within radius
one twentieth of one quarter. Below one fifth use the fourfold rank
bound at the last cutoff with enough budget. -/
theorem seven_early_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenEarlyData U S P a s) (ha : 1 / 7 ≤ a) : False := by
  have hP := D.hP
  have hl := D.hl
  have hu := D.hu
  have hm := D.hm
  have ha₀ : 0 < a := by linarith
  have hp : 1 / 20 < P s := by linarith
  rcases le_or_gt (1 / 5) a with h | h
  · have has : a ≤ s := by
      by_contra! h
      linarith only [hp, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h.le]
    have hcap := Row20.centered_le_radius hP ha₀ (h := 4) (by decide)
      (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hcap
    have hupper := Shared.profile_monotone hP.toIsProfile (show s ≤ 3 / 10 by linarith)
    have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h
    linarith only [hp, hcap, hupper, hzero]
  let t := min s ((1 + a) / 4)
  have hts : t ≤ s := min_le_left _ _
  have ht : t ≤ (1 + a) / 4 := min_le_right _ _
  have hat : a ≤ t := le_min (by linarith) (by linarith)
  have hcap := A10.projectedPower_window (t := t) hP (D.hd.and D.hx) ha₀ (by linarith)
    (by decide) (by norm_num; linarith) Row16.fourfoldRankCap
  rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t - a)
    (by linarith), sub_zero, max_eq_right (sub_nonneg.mpr hat)] at hcap
  have htail := Shared.profile_sub_le hP.toIsProfile hts
  have hcut : t = s ∨ t = (1 + a) / 4 := min_choice _ _
  rcases le_max_iff.mp hcap with hw | hw
  · have hphase := hw.trans (min_le_left _ _)
    norm_num at hphase
    rcases hcut with h | h <;> linarith
  · have hwidth := min_le_right a (t - a)
    rcases hcut with h | h <;> linarith

end Erdos361.Reciprocal
