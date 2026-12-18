module

public import Erdos361.Certificates.LowBandsResidual.Rank
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The band-five residual rank profile

The breakpoints give the small and large rank caps, with a reciprocal tail
from order 1000. The checker verifies the bounds at each breakpoint and
extends them through the final plateau.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The two rank caps at each breakpoint from arity five. -/
def profile5 : Profile :=
  ⟨5, (⟨1, 3⟩, ⟨10, 46⟩),
    [(6, (⟨2, 8⟩, ⟨7, 38⟩)),
     (7, (⟨2, 8⟩, ⟨7, 43⟩)),
     (8, (⟨2, 10⟩, ⟨6, 42⟩)),
     (9, (⟨2, 10⟩, ⟨5, 37⟩)),
     (10, (⟨2, 12⟩, ⟨5, 42⟩)),
     (11, (⟨2, 12⟩, ⟨5, 45⟩)),
     (12, (⟨1, 7⟩, ⟨4, 38⟩)),
     (13, (⟨1, 7⟩, ⟨4, 40⟩)),
     (14, (⟨1, 7⟩, ⟨4, 44⟩)),
     (15, (⟨1, 7⟩, ⟨4, 46⟩)),
     (16, (⟨1, 7⟩, ⟨3, 37⟩)),
     (18, (⟨1, 7⟩, ⟨1, 12⟩)),
     (19, (⟨1, 7⟩, ⟨3, 39⟩)),
     (20, (⟨1, 7⟩, ⟨3, 42⟩)),
     (21, (⟨1, 7⟩, ⟨3, 43⟩)),
     (22, (⟨1, 7⟩, ⟨3, 46⟩)),
     (23, (⟨1, 7⟩, ⟨1, 15⟩)),
     (24, (⟨1, 7⟩, ⟨1, 16⟩)),
     (25, (⟨1, 7⟩, ⟨3, 51⟩)),
     (26, (⟨1, 7⟩, ⟨3, 54⟩)),
     (27, (⟨1, 7⟩, ⟨3, 55⟩)),
     (28, (⟨1, 7⟩, ⟨1, 18⟩)),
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
     (62, (⟨1, 7⟩, ⟨2, 64⟩)),
     (64, (⟨1, 7⟩, ⟨2, 66⟩)),
     (66, (⟨1, 7⟩, ⟨2, 68⟩)),
     (68, (⟨1, 7⟩, ⟨2, 70⟩)),
     (70, (⟨1, 7⟩, ⟨2, 72⟩)),
     (72, (⟨1, 7⟩, ⟨2, 74⟩)),
     (74, (⟨1, 7⟩, ⟨1, 37⟩))]⟩

/-- The profile is antitone and its large cap includes the reciprocal limit. -/
theorem profile5_ok : profileOK profile5 = true := by decide +kernel

/-- The profile bounds the corrected ranks at the missing orders. -/
theorem caps5_ok : capsOK 420 38 profile5 = true := by decide +kernel

/-- The density cap supplied by the top alternative. -/
def band5TopCap (fixed : Bool) : NQ :=
  cond fixed (NQ.ofFrac 11 52) (NQ.ofFrac 1 5)

/-- The strip factor supplied by the top alternative. -/
def band5StripCap (fixed : Bool) : NQ :=
  cond fixed (NQ.ofFrac 11 52) (NQ.ofNat 1)

/-- The top density check at every missing order from 52. -/
theorem band5TopCap_checked : largeCapOK 420 52 5 (band5TopCap true) = true := by
  decide +kernel

/-- The small-quotient bound at an arity. -/
noncomputable def residualSmall5 (h : ℕ) : ℝ := profileSmall profile5 h

/-- The large-quotient bound at an arity. -/
noncomputable def residualLarge5 (h : ℕ) : ℝ := profileLarge profile5 h

private theorem four_le_of_not_dvd_420 {d : ℕ} (hd : 0 < d) (hm : ¬ d ∣ 420) : 4 ≤ d := by
  by_contra! h
  interval_cases d <;> norm_num at hm

/-- At arity five or higher, the profile bounds the rank density of a missing quotient. -/
theorem residual5_ranks {h d j : ℕ} (hh : 5 ≤ h) (hd : 0 < d) (hm : ¬ d ∣ 420) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < 38 → (j : ℝ) / d ≤ residualSmall5 h) ∧ (38 ≤ d → (j : ℝ) / d ≤ residualLarge5 h) :=
  capsOK_sound profile5_ok caps5_ok (by decide) hh (four_le_of_not_dvd_420 hd hm) hm hj hr

/-- Both rank caps are nonnegative and the large cap contains the reciprocal limit. -/
theorem residual5_caps_nonneg (h : ℕ) :
    0 ≤ residualSmall5 h ∧ 0 ≤ residualLarge5 h ∧ 1 / (h : ℝ) ≤ residualLarge5 h := by
  obtain ⟨-, -, hL⟩ := profileOK_sound profile5_ok
  refine ⟨?_, hL h⟩
  unfold residualSmall5 profileSmall real
  exact_mod_cast (profile5.atArity h).1.val_nonneg

end Erdos361.Certificates.LowBandsResidual
