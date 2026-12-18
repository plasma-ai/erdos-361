module

public import Erdos361.UpperBound.Rows.Row6.O2LeftRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Rows.Row6.O2K4Words
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Profile rows for the lower middle O2 band -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

/-- Affine bounds on the middle parameter-four case with threshold eight. -/
structure O2MiddleGates (a p w : ℝ) : Prop where
  floor : 3 / 28 - a ≤ p
  spanLo : 4 * p ≤ w
  spanHi : w ≤ 5 * p
  width : w ≤ 37 / 84 - 4 * a
  eight : 8 * a + 20 * p ≤ 1
  nine : 1 ≤ 9 * a + 8 * w - 20 * p
  kr5 : w ≤ 19 / 28 - 13 * a / 2

/-- The extra direct, reflected and rank bounds needed by the middle cells. -/
structure O2MiddleRows (P : ℝ → ℝ) (a p w : ℝ) : Prop extends O2IntervalRows P a p w where
  growthThree : P (3 * a) - P (3 * a + 3 * w) ≤ -(6 * p)
  reflect : ∀ (h : ℕ) (u v : ℝ), (h = 5 ∨ h = 6) → 0 ≤ u →
    1 - (6 * a + h * w) ≤ u → v ≤ 1 - 6 * a → P v - P u ≤ 4 * w - 10 * p
  consecutive : P (37 / 84) - P (37 / 84 - 3 * a) ≤ a
  rankThree : ∀ r : Fin 3 → ℕ, (r = ![1, 3, 3] ∨ r = ![2, 2, 3]) → ∀ t : Fin 3 → ℝ,
    (∀ i, 0 ≤ t i) → (∀ i, r i * (a + w) < t i) → ∑ i, t i ≤ 1 + a →
    ∑ i, windowMass P a (t i) ≤ a

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The actual parameter-four donor satisfies the rows used in the lower middle cells. -/
theorem o2_middle_rows (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4) (hexcess : 3 / 28 < P (37 / 84)) :
    O2MiddleRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith only [ha₁]
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith only [ha₂]) hexcess
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith only [hfloor, hexcess, ha₂]
  have hspan := D.span
  norm_num [hd, hk] at hspan
  have hw : 0 ≤ D.b - a := sub_nonneg.mpr D.b_ge
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨o2_interval_rows hP hclass (by linarith only [ha₁]) D hd hp
    (by linarith only [hspan, hp]) hexcess, ?_, ?_, by linarith only [hfloor], ?_⟩
  · have hg := o2_k4_growth hP D ha hd hk hp (h := 3) (m := 3) le_rfl (by norm_num) le_rfl
    norm_num at hg
    linarith only [hg]
  · intro h u v hh hu hlo hhi
    rcases le_or_gt u v with huv | huv
    swap
    · linarith only [profile_monotone hP.toIsProfile huv.le, hspan, hp]
    have hh₀ : 4 ≤ h := by omega
    have hg := o2_k4_growth hP D ha hd hk hp (m := 6) (by omega : 3 ≤ h) (by omega) (by omega)
    rw [ite_eq_right (by omega : h ≠ 3)] at hg
    push_cast [Nat.cast_sub hh₀] at hg
    have hreflect := reflectRow hP.toIsProfile hP.omits hx (h := 1) (by norm_num) 0
      (bot := 6 * a) (top := 6 * a + h * (D.b - a)) (b := u) (t := v) (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg h) hw)) hu huv
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at hreflect
    rw [max_eq_left (by linarith only [hlo] : 1 - (6 * a + h * (D.b - a)) - u ≤ 0),
      max_eq_left (by linarith only [hhi] : v - 1 + 6 * a ≤ 0)] at hreflect
    linarith only [hg, hreflect]
  · intro r hr t ht hreach hbudget
    rw [show a + (D.b - a) = D.b by ring] at hreach
    exact o2_k4_word_three hP hclass ha₁ ha₂ D hd hk hexcess r hr t ht hreach hbudget

end Erdos361.Row6
