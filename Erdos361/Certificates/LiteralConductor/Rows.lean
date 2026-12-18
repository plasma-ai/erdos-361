module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Width inequalities for the literal conductor ceilings -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

open scoped Pointwise

/-- The quotient orders and normalized targets left by divisibility by `420`. -/
def literalCases : List (ℕ × ℕ) :=
  [(16, 4), (16, 8), (18, 6), (24, 12), (25, 5), (27, 3), (27, 9)]

/-- The conductor ceiling is `1/8` at order `24` and `7/30` at the other orders. -/
def literalCeilingQ (e : ℕ) : ℚ := if e = 24 then 1 / 8 else 7 / 30

/-- Physical width, target, reflection and absent-label inequalities in the finite conductor
comparison. The word inequalities allow repeated labels. -/
structure WidthsHold (e b : ℕ) (T : Finset (ZMod e)) (z : ZMod e → ℝ) : Prop where
  /-- All widths are nonnegative. -/
  nonneg : ∀ r, 0 ≤ z r
  /-- Absent labels have zero width. -/
  absent : ∀ r, r ∉ insert 0 T → z r = 0
  /-- Every label has width at most the cutoff. -/
  site : ∀ r, z r ≤ 7 / 30
  /-- Words hitting the target give a width bound with the tail and a bound with reflection. -/
  target : ∀ h, 1 ≤ h → h ≤ 6 → ∀ w : Fin h → ZMod e, (∀ i, w i ∈ T) → ∑ i, w i = b →
    ∑ i, z (w i) ≤ (h : ℝ) * (7 / 30) - 1 + literalCeilingQ e ∧
    ∑ i, z (w i) + 2 * z 0 ≤ ((h : ℝ) + 2) * (7 / 30) - 1
  /-- Words hitting an absent label other than the target start at or above the cutoff. -/
  wordAbsent : ∀ h, 1 ≤ h → h ≤ 6 → ∀ w : Fin h → ZMod e, (∀ i, w i ∈ T) →
    ∑ i, w i ∉ insert 0 T → ∑ i, w i ≠ b → ∑ i, z (w i) ≤ ((h : ℝ) - 1) * (7 / 30)

/-- The literal conductor check bounds the sum of widths by `e/30` on every admissible
support at an allowed order and normalized target. -/
def LiteralConductorFinite : Prop :=
  ∀ (e b : ℕ) [NeZero e], (e, b) ∈ literalCases → ∀ T : Finset (ZMod e), (0 : ZMod e) ∉ T →
    (b : ZMod e) ∉ insert 0 T + insert 0 T + insert 0 T →
    ∀ z : ZMod e → ℝ, WidthsHold e b T z → ∑ r, z r ≤ (e : ℝ) / 30

end Erdos361.Certificates.LiteralConductor
