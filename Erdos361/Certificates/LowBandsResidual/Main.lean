module

public import Erdos361.Certificates.LowBandsResidual.Data
public import Erdos361.Certificates.BandsScalar.Cover
public import Erdos361.UpperBound.Outer.Bands.ScalarAssembly
import Erdos361.Certificates.BandsScalar.StairSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The band-nine residual cover in real terms

The caps of the recorded profile bound every missing rank from the band index on, the top
cap `6/47` bounds every missing top order from 40 on, and the two branches cover every
normalized minimum up to the trim `7/110`. -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The small quotient cap of the band-nine residual profile. -/
noncomputable def residualSmall (h : ℕ) : ℝ := profileSmall profile h

/-- The large quotient cap of the band-nine residual profile. -/
noncomputable def residualLarge (h : ℕ) : ℝ := profileLarge profile h

/-- Every order outside the period `27720` is at least 13. -/
private theorem four_le_of_not_dvd {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 27720) : 4 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- Every missing rank at an arity from 9 on is bounded by the small cap below 30 and by the
large cap from 30 on. -/
theorem residual_ranks {h d j : ℕ} (hh : 9 ≤ h) (hd : 0 < d) (hm : ¬ d ∣ 27720) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < 30 → (j : ℝ) / d ≤ residualSmall h) ∧ (30 ≤ d → (j : ℝ) / d ≤ residualLarge h) :=
  capsOK_sound profile_ok caps_ok (by decide) hh (four_le_of_not_dvd hd hm) hm hj hr

/-- The bounded top branch has cap `6/47`. -/
theorem real_fixedTop_cap : real fixedTop.cap = 6 / 47 := by
  rw [show fixedTop.cap = ⟨6, 46⟩ from rfl]
  simp [real, NQ.val, NQ.den]

/-- Every missing top order from 40 on has ratio at most `6/47` at arity 9. -/
theorem residual_top {d j : ℕ} (hd : 40 ≤ d) (hm : ¬ d ∣ 27720) (hj : 1 ≤ j)
    (hr : 9 * (j - 1) + 2 ≤ d) : (j : ℝ) / d ≤ 6 / 47 := by
  rw [← real_fixedTop_cap]
  have hs : evenSaving 9 d = 0 := rfl
  exact largeCapOK_sound top_ok hm (by norm_num) hd hj (by omega)

/-- Both caps are nonnegative, and the large cap is at least the reciprocal arity. -/
theorem residual_caps_nonneg (h : ℕ) :
    0 ≤ residualSmall h ∧ 0 ≤ residualLarge h ∧ 1 / (h : ℝ) ≤ residualLarge h := by
  obtain ⟨-, -, hf⟩ := profileOK_sound profile_ok
  refine ⟨?_, hf h⟩
  unfold residualSmall profileSmall real
  exact_mod_cast (profile.atArity h).1.val_nonneg

/-- The branch whose top index diverges covers every scale up to `7/110`. -/
theorem residual_cover_diverging :
    ScalarCover 9 (7 / 110) residualSmall residualLarge (1 / (9 : ℝ)) 1 := by
  intro a mass ha haA hmodel
  have hcap : real diverging.cap = 1 / (9 : ℝ) := by
    rw [show diverging.cap = ⟨1, 8⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have hstrip : real diverging.strip = 1 := by
    rw [show diverging.strip = ⟨1, 0⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have htrim : real diverging.trim = 7 / 110 := by
    rw [show diverging.trim = ⟨7, 109⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  rw [← hcap, ← hstrip] at hmodel
  exact (branch_rows_lt (by norm_num) ha (htrim ▸ haA) diverging_ok.1
    (traceOK_sound profile_ok diverging_ok.2) hmodel).le

/-- The branch with a bounded top index covers every scale up to `7/110`. -/
theorem residual_cover_fixedTop :
    ScalarCover 9 (7 / 110) residualSmall residualLarge (6 / 47) (6 / 47) := by
  intro a mass ha haA hmodel
  have hstrip : real fixedTop.strip = 6 / 47 := by
    rw [show fixedTop.strip = ⟨6, 46⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have htrim : real fixedTop.trim = 7 / 110 := by
    rw [show fixedTop.trim = ⟨7, 109⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have hmodel' : ScalarRowModel 9 a residualSmall residualLarge (real fixedTop.cap)
      (real fixedTop.strip) mass := by
    rw [real_fixedTop_cap, hstrip]
    exact hmodel
  exact (branch_rows_lt (by norm_num) ha (htrim ▸ haA) fixedTop_ok.1
    (traceOK_sound profile_ok fixedTop_ok.2) hmodel').le

end Erdos361.Certificates.LowBandsResidual
