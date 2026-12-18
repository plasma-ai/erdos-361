module

public import Erdos361.Certificates.LowBandsResidual.Data7
public import Erdos361.Certificates.LowBandsResidual.CellSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The band-seven residual cover in real terms

The caps of the recorded profile bound every missing rank from the band index on, the top
cap `7/44` bounds every missing top order from 44 on with the plain rank, the branch whose top
index diverges covers every normalized minimum up to `7/108`, and the bounded branch every
normalized minimum up to the trim `1/12`, both closing at the baseline with mixed words. -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The small quotient cap of the band-seven residual profile. -/
noncomputable def residualSmall7 (h : ℕ) : ℝ := profileSmall profile7 h

/-- The large quotient cap of the band-seven residual profile. -/
noncomputable def residualLarge7 (h : ℕ) : ℝ := profileLarge profile7 h

/-- Every order outside the period `840` is at least 9. -/
private theorem four_le_of_not_dvd_840 {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 840) : 4 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- Every missing rank at an arity from 7 on is bounded by the small cap below 32 and by the
large cap from 32 on. -/
theorem residual7_ranks {h d j : ℕ} (hh : 7 ≤ h) (hd : 0 < d) (hm : ¬ d ∣ 840) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < 32 → (j : ℝ) / d ≤ residualSmall7 h) ∧ (32 ≤ d → (j : ℝ) / d ≤ residualLarge7 h) :=
  capsOK_sound profile7_ok caps7_ok (by decide) hh (four_le_of_not_dvd_840 hd hm) hm hj hr

/-- The bounded top branch has cap `7/44`. -/
theorem real_fixedTop7_cap : real fixedTop7.cap = 7 / 44 := by
  rw [show fixedTop7.cap = ⟨7, 43⟩ from rfl]
  simp [real, NQ.val, NQ.den]

/-- Every missing top order from 44 on has ratio at most `7/44` at arity 7, without the even
saving. -/
theorem residual7_top {d j : ℕ} (hd : 44 ≤ d) (hm : ¬ d ∣ 840) (hj : 1 ≤ j)
    (hr : 7 * (j - 1) + 2 ≤ d) : (j : ℝ) / d ≤ 7 / 44 := by
  rw [← real_fixedTop7_cap]
  exact topCapOK_sound top7_ok hm (by norm_num) hd hj hr

/-- Both caps are nonnegative, and the large cap is at least the reciprocal arity. -/
theorem residual7_caps_nonneg (h : ℕ) :
    0 ≤ residualSmall7 h ∧ 0 ≤ residualLarge7 h ∧ 1 / (h : ℝ) ≤ residualLarge7 h := by
  obtain ⟨-, -, hf⟩ := profileOK_sound profile7_ok
  refine ⟨?_, hf h⟩
  unfold residualSmall7 profileSmall real
  exact_mod_cast (profile7.atArity h).1.val_nonneg

/-- The branch whose top index diverges covers every scale up to `7/108`. -/
theorem residual7_cover_diverging :
    MixedScalarCover 7 840 30 (7 / 108) residualSmall7 residualLarge7 (1 / 7) 1 := by
  have hcap : real diverging7.cap = 1 / 7 := by
    rw [show diverging7.cap = ⟨1, 6⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have hstrip : real diverging7.strip = 1 := by
    rw [show diverging7.strip = ⟨1, 0⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have htrim : real diverging7.trim = 7 / 108 := by
    rw [show diverging7.trim = ⟨7, 107⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have h := wordBranch_cover (q := 16) profile7_ok (by decide) diverging7_ok
  rw [hcap, hstrip, htrim] at h
  exact h

/-- The branch with a bounded top index covers every scale up to `1/12`. -/
theorem residual7_cover_fixedTop :
    MixedScalarCover 7 840 30 (1 / 12) residualSmall7 residualLarge7 (7 / 44) (7 / 44) := by
  have hstrip : real fixedTop7.strip = 7 / 44 := by
    rw [show fixedTop7.strip = ⟨7, 43⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have htrim : real fixedTop7.trim = 1 / 12 := by
    rw [show fixedTop7.trim = ⟨1, 11⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have h := wordBranch_cover (q := 16) profile7_ok (by decide) fixedTop7_ok
  rw [real_fixedTop7_cap, hstrip, htrim] at h
  exact h

end Erdos361.Certificates.LowBandsResidual
