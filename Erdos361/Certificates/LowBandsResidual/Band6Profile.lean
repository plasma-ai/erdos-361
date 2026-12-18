module

public import Erdos361.Certificates.LowBandsResidual.Rank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The band-six residual rank profile

The breakpoints give the small and large rank caps, with a reciprocal tail
from order 1000. The checker verifies the bounds at each breakpoint and
extends them through the final plateau.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The two rank caps at each breakpoint from arity six. -/
def profile6 : Profile :=
  ⟨6, (⟨2, 8⟩, ⟨2, 10⟩),
    [(7, (⟨2, 8⟩, ⟨6, 36⟩)),
     (8, (⟨2, 10⟩, ⟨6, 42⟩)),
     (9, (⟨2, 10⟩, ⟨5, 37⟩)),
     (10, (⟨2, 12⟩, ⟨4, 32⟩)),
     (11, (⟨2, 12⟩, ⟨1, 8⟩)),
     (12, (⟨1, 7⟩, ⟨4, 38⟩)),
     (13, (⟨1, 7⟩, ⟨4, 40⟩)),
     (14, (⟨1, 7⟩, ⟨3, 31⟩)),
     (16, (⟨1, 7⟩, ⟨1, 11⟩)),
     (18, (⟨1, 7⟩, ⟨1, 12⟩)),
     (19, (⟨1, 7⟩, ⟨3, 39⟩)),
     (20, (⟨1, 7⟩, ⟨3, 42⟩)),
     (21, (⟨1, 7⟩, ⟨3, 43⟩)),
     (22, (⟨1, 7⟩, ⟨3, 46⟩)),
     (23, (⟨1, 7⟩, ⟨1, 15⟩)),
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
     (56, (⟨1, 7⟩, ⟨2, 58⟩)),
     (58, (⟨1, 7⟩, ⟨2, 60⟩)),
     (60, (⟨1, 7⟩, ⟨2, 62⟩)),
     (62, (⟨1, 7⟩, ⟨1, 31⟩))]⟩

/-- The profile is antitone and its large cap includes the reciprocal limit. -/
theorem profile6_ok : profileOK profile6 = true := by decide +kernel

/-- The profile bounds the corrected ranks at the missing orders. -/
theorem caps6_ok : capsOK 420 32 profile6 = true := by decide +kernel

/-- The small-quotient bound at an arity. -/
noncomputable def residualSmall6 (h : ℕ) : ℝ := profileSmall profile6 h

/-- The large-quotient bound at an arity. -/
noncomputable def residualLarge6 (h : ℕ) : ℝ := profileLarge profile6 h

private theorem four_le_of_not_dvd_420 {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 420) : 4 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- At arity six or higher, the profile bounds the rank density of a missing quotient. -/
theorem residual6_ranks {h d j : ℕ} (hh : 6 ≤ h) (hd : 0 < d) (hm : ¬ d ∣ 420) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < 32 → (j : ℝ) / d ≤ residualSmall6 h) ∧ (32 ≤ d → (j : ℝ) / d ≤ residualLarge6 h) :=
  capsOK_sound profile6_ok caps6_ok (by decide) hh (four_le_of_not_dvd_420 hd hm) hm hj hr

/-- Both rank caps are nonnegative and the large cap contains the reciprocal limit. -/
theorem residual6_caps_nonneg (h : ℕ) :
    0 ≤ residualSmall6 h ∧ 0 ≤ residualLarge6 h ∧ 1 / (h : ℝ) ≤ residualLarge6 h := by
  obtain ⟨-, -, hL⟩ := profileOK_sound profile6_ok
  refine ⟨?_, hL h⟩
  unfold residualSmall6 profileSmall real
  exact_mod_cast (profile6.atArity h).1.val_nonneg

end Erdos361.Certificates.LowBandsResidual
