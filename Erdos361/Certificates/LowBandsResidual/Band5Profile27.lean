module

public import Erdos361.Certificates.LowBandsResidual.Band5Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Band-five residual ranks with half-full bounds through order 27 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The rank caps when order 28 is the first large order. -/
def profile5Through27 : Profile :=
  ⟨5, (⟨1, 3⟩, ⟨7, 31⟩),
    [(6, (⟨2, 8⟩, ⟨2, 10⟩)),
     (7, (⟨2, 8⟩, ⟨6, 36⟩)),
     (8, (⟨2, 10⟩, ⟨6, 42⟩)),
     (9, (⟨2, 10⟩, ⟨4, 28⟩)),
     (10, (⟨2, 12⟩, ⟨4, 32⟩)),
     (11, (⟨2, 12⟩, ⟨1, 8⟩)),
     (12, (⟨1, 7⟩, ⟨3, 28⟩)),
     (14, (⟨1, 7⟩, ⟨3, 30⟩)),
     (15, (⟨1, 7⟩, ⟨3, 31⟩)),
     (16, (⟨1, 7⟩, ⟨1, 11⟩)),
     (18, (⟨1, 7⟩, ⟨1, 12⟩)),
     (19, (⟨1, 7⟩, ⟨3, 39⟩)),
     (20, (⟨1, 7⟩, ⟨3, 42⟩)),
     (21, (⟨1, 7⟩, ⟨2, 28⟩)),
     (28, (⟨1, 7⟩, ⟨2, 30⟩)),
     (30, (⟨1, 7⟩, ⟨2, 32⟩)),
     (32, (⟨1, 7⟩, ⟨1, 17⟩)),
     (34, (⟨1, 7⟩, ⟨2, 36⟩)),
     (36, (⟨1, 7⟩, ⟨2, 38⟩)),
     (38, (⟨1, 7⟩, ⟨2, 40⟩)),
     (40, (⟨1, 7⟩, ⟨2, 42⟩)),
     (42, (⟨1, 7⟩, ⟨2, 44⟩)),
     (44, (⟨1, 7⟩, ⟨2, 46⟩)),
     (46, (⟨1, 7⟩, ⟨2, 48⟩)),
     (48, (⟨1, 7⟩, ⟨2, 50⟩)),
     (50, (⟨1, 7⟩, ⟨2, 52⟩)),
     (52, (⟨1, 7⟩, ⟨2, 54⟩)),
     (54, (⟨1, 7⟩, ⟨2, 56⟩)),
     (56, (⟨1, 7⟩, ⟨1, 28⟩))]⟩

/-- The profile is antitone and its large cap includes the reciprocal limit. -/
theorem profile5Through27_ok : profileOK profile5Through27 = true := by decide +kernel

/-- The profile bounds the corrected ranks at the missing orders. -/
theorem caps5Through27_ok : capsOK 420 28 profile5Through27 = true := by decide +kernel

/-- The small-quotient bound at an arity. -/
noncomputable def residualSmall5Through27 (h : ℕ) : ℝ := profileSmall profile5Through27 h

/-- The large-quotient bound at an arity. -/
noncomputable def residualLarge5Through27 (h : ℕ) : ℝ := profileLarge profile5Through27 h

private theorem four_le_of_not_dvd_420_through27 {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 420) : 4 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- At arity five or higher, the profile bounds the rank density of a missing quotient. -/
theorem residual5Through27_ranks {h d j : ℕ} (hh : 5 ≤ h) (hd : 0 < d) (hm : ¬ d ∣ 420) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < 28 → (j : ℝ) / d ≤ residualSmall5Through27 h) ∧ (28 ≤ d → (j : ℝ) / d ≤ residualLarge5Through27 h) :=
  capsOK_sound profile5Through27_ok caps5Through27_ok (by decide) hh (four_le_of_not_dvd_420_through27 hd hm) hm hj hr

/-- Both rank caps are nonnegative and the large cap contains the reciprocal limit. -/
theorem residual5Through27_caps_nonneg (h : ℕ) :
    0 ≤ residualSmall5Through27 h ∧ 0 ≤ residualLarge5Through27 h ∧ 1 / (h : ℝ) ≤ residualLarge5Through27 h := by
  obtain ⟨-, -, hL⟩ := profileOK_sound profile5Through27_ok
  refine ⟨?_, hL h⟩
  unfold residualSmall5Through27 profileSmall real
  exact_mod_cast (profile5Through27.atArity h).1.val_nonneg

/-- Uniform caps used in the one-row high-scale comparison. -/
theorem residual5Through27_caps_le_quarter {h : ℕ} (hh : 5 ≤ h) :
    residualSmall5Through27 h ≤ 1 / 4 ∧ residualLarge5Through27 h ≤ 1 / 4 := by
  obtain ⟨hP, hL, -⟩ := profileOK_sound profile5Through27_ok
  have hsmall : residualSmall5Through27 5 = 1 / 4 := by
    change real (⟨1, 3⟩ : NQ) = _
    norm_num [real, NQ.val, NQ.den]
  have hlarge : residualLarge5Through27 5 ≤ 1 / 4 := by
    change real (⟨7, 31⟩ : NQ) ≤ _
    norm_num [real, NQ.val, NQ.den]
  exact ⟨(hP hh).trans_eq hsmall, (hL hh).trans hlarge⟩

end Erdos361.Certificates.LowBandsResidual
