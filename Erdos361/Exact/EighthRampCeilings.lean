module

public import Erdos361.Exact.EighthRampCeilingsPrime
public import Erdos361.Exact.EighthRampEightNine
public import Erdos361.UpperBound.Rows.Row22.WindowCosts
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Lev prefix at equality on the ramp above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row22 Shared

/-- Lowering the ceiling by at most ε raises the largest Lev term by
at most ε, even if its maximizing index changes. -/
private theorem eighth_ramp_lev {t C H ε : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C) (hc : C ≤ H) (hε : H - C ≤ ε) :
    T7.levBound t C ≤ T7.levBound t H + ε := by
  let k := ⌊C / t⌋₊
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hterm := T7.levTerm_le_levBound ht (hC.trans hc) k
  have h₁ := div_le_self (sub_nonneg.mpr hc) (by linarith : 1 ≤ (k : ℝ) + 1)
  have h₂ := div_le_self (div_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ (k : ℝ) + 1))
    (by linarith : 1 ≤ (k : ℝ) + 2)
  have hdiff : T7.levBound t C = (2 * t - H / (k + 1)) / (k + 2) +
      (H - C) / (k + 1) / (k + 2) := by
    rw [← add_div, sub_div, sub_add_sub_cancel]
    rfl
  rw [hdiff]
  exact add_le_add hterm (h₂.trans (h₁.trans hε))

/-- The order-thirteen ceiling is approached from below. All the other
ceilings apply directly, including the one at order eleven. -/
theorem eighth_ramp_windowLev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s) (t : ℝ) :
    P t ≤ windowLev s t := by
  by_cases ht : 0 < t
  · simp only [windowLev, levBoundZero, ite_eq_left ht, max_eq_left (by positivity : 0 ≤ t / 16)]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C := max 0 (ceilingThirteen s - ε)
    have hC : 0 ≤ C := le_max_left _ _
    have hc : C < ceilingThirteen s :=
      max_lt (by unfold ceilingThirteen; linarith [D.hu]) (by linarith)
    have h := T7.levPrefix_le_of_ceilings D.hP D.hD ht (by norm_num) (by norm_num)
      (by linarith [D.hu] : 0 ≤ 1 - 2 * s) hC
      (eighth_ramp_eight_nine D (Or.inl rfl)) (eighth_ramp_eight_nine D (Or.inr rfl))
      (eighth_ramp_eleven D) (eighth_ramp_thirteen D hC hc)
    have hc' : ceilingThirteen s - ε ≤ C := le_max_right _ _
    have hlev := eighth_ramp_lev ht hC hc.le (show ceilingThirteen s - C ≤ ε by linarith)
    apply h.trans
    unfold T7.levPrefix
    simp only [max_add]
    repeat' first | apply max_le_max | exact le_add_of_nonneg_right hε.le
    linarith only [hlev, hε]
  · rw [profile_of_nonpos D.hP.toIsProfile (le_of_not_gt ht), windowLev_of_nonpos (le_of_not_gt ht)]

end Erdos361.Reciprocal
