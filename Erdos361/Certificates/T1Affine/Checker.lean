module

public import Erdos361.Certificates.Kernel
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Exact affine inequalities on closed cells -/

@[expose] public section

namespace Erdos361.Certificates.Affine

/-- An affine expression written with a nonnegative and a negative part for each coefficient. -/
structure Gate where
  /-- The nonnegative part of the slope. -/
  slopePos : NQ
  /-- The negative part of the slope. -/
  slopeNeg : NQ
  /-- The nonnegative part of the intercept. -/
  interceptPos : NQ
  /-- The negative part of the intercept. -/
  interceptNeg : NQ

/-- The gate is nonnegative at the real cutoff `c`. -/
def Gate.Holds (g : Gate) (c : ℝ) : Prop :=
  0 ≤ ((g.slopePos.val : ℝ) - g.slopeNeg.val) * c +
    ((g.interceptPos.val : ℝ) - g.interceptNeg.val)

/-- Compare the positive and negative terms at a nonnegative rational cutoff. -/
def Gate.checkAt (g : Gate) (c : NQ) : Bool :=
  NQ.le ((g.slopeNeg.mul c).add g.interceptNeg) ((g.slopePos.mul c).add g.interceptPos)

/-- Check both endpoints of one closed cell. -/
def Gate.check (lo hi : NQ) (g : Gate) : Bool := g.checkAt lo && g.checkAt hi

/-- A passing endpoint check gives the corresponding real inequality. -/
theorem Gate.checkAt_sound {g : Gate} {c : NQ} (h : g.checkAt c = true) :
    g.Holds c.val := by
  have hq := (NQ.le_iff _ _).mp h
  simp only [NQ.val_add, NQ.val_mul] at hq
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hr
  unfold Gate.Holds
  linarith only [hr]

/-- An affine gate is nonnegative on the entire cell if it passes both endpoint checks. -/
theorem Gate.check_sound {g : Gate} {lo hi : NQ} (h : g.check lo hi = true) {c : ℝ}
    (hlo : (lo.val : ℝ) ≤ c) (hhi : c ≤ (hi.val : ℝ)) : g.Holds c := by
  obtain ⟨hl, hh⟩ := Bool.and_eq_true_iff.mp h
  have hl' := Gate.checkAt_sound hl
  have hh' := Gate.checkAt_sound hh
  unfold Gate.Holds at *
  by_cases hs : (g.slopeNeg.val : ℝ) ≤ g.slopePos.val
  · linarith only [hl', mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlo)]
  · linarith only [hh', mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hhi)]

/-- A passing cell certifies every gate in its list on the whole interval. -/
theorem checkList_sound {lo hi : NQ} {gates : List Gate}
    (h : gates.all (Gate.check lo hi) = true) {c : ℝ}
    (hlo : (lo.val : ℝ) ≤ c) (hhi : c ≤ (hi.val : ℝ)) : ∀ g ∈ gates, g.Holds c :=
  fun g hg => Gate.check_sound (List.all_eq_true.mp h g hg) hlo hhi

end Erdos361.Certificates.Affine
