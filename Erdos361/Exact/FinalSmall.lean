module

public import Erdos361.Exact.FinalSwitchProfile
import Erdos361.Exact.FinalPair
import Erdos361.Exact.FinalSmallExcess
import Erdos361.Exact.FinalThirteenDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The order-thirteen alternative at small minimum scale

A profile attaining 3/28 at 37/84 with minimum scale at most 1/24
fills the zero label modulo thirteen. Its minimum scale is zero.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Every small-scale equality profile has a full zero label modulo thirteen. -/
theorem final_small (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28) (ha : a ≤ 1 / 24) :
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (37 / 84) 13 μ lam ∧ μ 0 = 37 / 84 := by
  by_contra hnot
  rcases le_total a (1 / 200) with h | h
  · obtain ⟨_, _, _, _, hy, hY, hu, hv, huv, hw⟩ := final_short_excess hP hclass hm h
    exact hw.not_ge (final_shortPairCap hP hclass hm hnot hy hY hu hv huv)
  · obtain ⟨_, _, _, _, _, _, hlC, hla, hy, hY, hu, hv, huv, hw⟩ :=
      final_small_excess hP hclass hm h ha
    exact hw.not_ge (final_smallPairCap hP hclass hm hlC hla hy hY hu hv huv)

/-- The small-scale branch of the classification at the second switch. -/
theorem final_small_classification (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28) (ha : a ≤ 1 / 24) :
    a = 0 ∧ (∀ᶠ n in U, ¬ 13 ∣ n) ∧ FinalThirteenCases U S P := by
  obtain ⟨μ, lam, hL, he⟩ := final_small hP hclass hm ha
  refine ⟨?_, final_thirteen_not_dvd hP hL he, Or.inr (Or.inr (Or.inr ⟨μ, lam, hL, he⟩))⟩
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have h := labelMass_le_width (by decide) hP (by norm_num) hL 0
  rw [max_eq_right (by linarith : 0 ≤ (37 / 84 : ℝ) - a)] at h
  linarith

end Erdos361.Reciprocal
