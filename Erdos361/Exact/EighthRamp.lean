module

public import Erdos361.Exact.EighthRampData
import Erdos361.Exact.EighthRampAnchor
import Erdos361.Exact.EighthRampCeilings
import Erdos361.Exact.EighthRampLarge
import Erdos361.Exact.EighthRampPair
import Erdos361.Exact.EighthRampWindows
import Mathlib.Tactic.Linarith

/-! # Classification on the order-eleven ramp above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A positive loss in the zero class forces an endpoint tie. -/
theorem eighth_ramp_alternative (D : EighthRampData U S P a s) :
    (s = 91 / 240 ∨ s = 27 / 70) ∧ 1 / 24 < a ∧ P (23 / 60) = 1 / 12 :=
  eighth_ramp_anchor D (eighth_ramp_windows D (eighth_ramp_pair D) (eighth_ramp_windowLev D))
    (eighth_ramp_large D)

/-- Every equality profile fills the multiples of eleven, except
possibly at an endpoint where the anchor bound is also attained. -/
theorem eighth_ramp (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ ¬11 ∣ n) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hl : 91 / 240 ≤ s) (hu : s ≤ 27 / 70) (ha : 0 ≤ a)
    (hm : P s = (4 * s - 3 / 5) / 11) :
    (∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s) ∨
      (s = 91 / 240 ∨ s = 27 / 70) ∧ 1 / 24 < a ∧ P (23 / 60) = 1 / 12 := by
  apply or_iff_not_imp_left.mpr
  intro h
  refine eighth_ramp_alternative ⟨hP, hS, hx, hl, hu, ha, hm, ?_⟩
  intro μ lam hL
  have hs : 0 ≤ s := by linarith
  have hw : μ 0 ≤ s := (labelMass_le_width (by decide) hP hs hL 0).trans
    (max_le hs (sub_le_self _ ha))
  exact hw.lt_of_ne fun he => h ⟨μ, lam, hL, he⟩

end Erdos361.Reciprocal
