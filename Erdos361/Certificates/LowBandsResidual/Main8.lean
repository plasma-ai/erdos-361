module

public import Erdos361.Certificates.LowBandsResidual.Data8
public import Erdos361.Certificates.LowBandsResidual.CellSound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The band-eight residual cover in real terms

The caps of the recorded profile bound every missing rank from the band index on, the top
cap `7/50` bounds every missing top order from 44 on with the plain rank, and the two branches
cover every normalized minimum up to the trim `7/90`, closing at the baseline with mixed
words. -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The small quotient cap of the band-eight residual profile. -/
noncomputable def residualSmall8 (h : ℕ) : ℝ := profileSmall profile8 h

/-- The large quotient cap of the band-eight residual profile. -/
noncomputable def residualLarge8 (h : ℕ) : ℝ := profileLarge profile8 h

/-- Every order outside the period `2520` is at least 11. -/
private theorem four_le_of_not_dvd {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 2520) : 4 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- Every missing rank at an arity from 8 on is bounded by the small cap below 30 and by the
large cap from 30 on. -/
theorem residual8_ranks {h d j : ℕ} (hh : 8 ≤ h) (hd : 0 < d) (hm : ¬ d ∣ 2520) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < 30 → (j : ℝ) / d ≤ residualSmall8 h) ∧ (30 ≤ d → (j : ℝ) / d ≤ residualLarge8 h) :=
  capsOK_sound profile8_ok caps8_ok (by decide) hh (four_le_of_not_dvd hd hm) hm hj hr

/-- The bounded top branch has cap `7/50`. -/
theorem real_fixedTop8_cap : real fixedTop8.cap = 7 / 50 := by
  rw [show fixedTop8.cap = ⟨7, 49⟩ from rfl]
  simp [real, NQ.val, NQ.den]

/-- Every missing top order from 44 on has ratio at most `7/50` at arity 8, without the even
saving. -/
theorem residual8_top {d j : ℕ} (hd : 44 ≤ d) (hm : ¬ d ∣ 2520) (hj : 1 ≤ j)
    (hr : 8 * (j - 1) + 2 ≤ d) : (j : ℝ) / d ≤ 7 / 50 := by
  rw [← real_fixedTop8_cap]
  exact topCapOK_sound top8_ok hm (by norm_num) hd hj hr

/-- Both caps are nonnegative, and the large cap is at least the reciprocal arity. -/
theorem residual8_caps_nonneg (h : ℕ) :
    0 ≤ residualSmall8 h ∧ 0 ≤ residualLarge8 h ∧ 1 / (h : ℝ) ≤ residualLarge8 h := by
  obtain ⟨-, -, hf⟩ := profileOK_sound profile8_ok
  refine ⟨?_, hf h⟩
  unfold residualSmall8 profileSmall real
  exact_mod_cast (profile8.atArity h).1.val_nonneg

/-- The branch whose top index diverges covers every scale up to `7/90`. -/
theorem residual8_cover_diverging :
    MixedScalarCover 8 2520 30 (7 / 90) residualSmall8 residualLarge8 (1 / 8) 1 := by
  have hcap : real diverging8.cap = 1 / 8 := by
    rw [show diverging8.cap = ⟨1, 7⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have hstrip : real diverging8.strip = 1 := by
    rw [show diverging8.strip = ⟨1, 0⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have htrim : real diverging8.trim = 7 / 90 := by
    rw [show diverging8.trim = ⟨7, 89⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have h := wordBranch_cover (q := 16) profile8_ok (by decide) diverging8_ok
  rw [hcap, hstrip, htrim] at h
  exact h

/-- The branch with a bounded top index covers every scale up to `7/90`. -/
theorem residual8_cover_fixedTop :
    MixedScalarCover 8 2520 30 (7 / 90) residualSmall8 residualLarge8 (7 / 50) (7 / 50) := by
  have hstrip : real fixedTop8.strip = 7 / 50 := by
    rw [show fixedTop8.strip = ⟨7, 49⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have htrim : real fixedTop8.trim = 7 / 90 := by
    rw [show fixedTop8.trim = ⟨7, 89⟩ from rfl]
    simp [real, NQ.val, NQ.den]
  have h := wordBranch_cover (q := 16) profile8_ok (by decide) fixedTop8_ok
  rw [real_fixedTop8_cap, hstrip, htrim] at h
  exact h

end Erdos361.Certificates.LowBandsResidual
