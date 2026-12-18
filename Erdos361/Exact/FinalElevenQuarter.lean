module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.DefectivePureTriple
import Erdos361.UpperBound.General.QuarterBridge
import Mathlib.Tactic.Linarith

/-! # The order-eleven ramp above the packing range -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The reversed windows and the quarter bridge give strict bounds on opposite sides of
the ramp height. The last filling inequality loses its margin at the right endpoint. -/
theorem final_eleven_quarter (hP : StandingProfile U S P a) (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs : 61 / 140 ≤ s) (hs' : s < 4 / 9)
    (ha : (24 * s - 7) / 33 < a) (ha' : a < s / 4) : P s < (5 * s - 1) / 11 := by
  have ha0 : 0 < a := by linarith
  rcases lt_or_ge a ((5 * s - 1) / 11) with hlo | hhi
  · let B := max a ((4 * s - 1 - 3 * a) / 4)
    have hB : B < (5 * s - 1) / 11 := max_lt hlo (by linarith)
    have hB₁ : (4 * s - 1 - 3 * a) / 4 ≤ B := le_max_right _ _
    exact lt_of_le_of_lt (profile_le_of_fourReversedWindows hP ha0 hcap
      (by linarith) (by linarith) (by linarith) (by linarith) (le_max_left _ _)) hB
  · let B := (5 * s - 1) / 11 - (4 / 9 - s) / 1000
    have hB : B < (5 * s - 1) / 11 := by unfold B; linarith only [hs']
    have hz := leastWindow_one_le_of_defectivePureTriple hP h420 ha0 (s := s)
      (by linarith) (by linarith)
    have hξ : 0 ≤ 4 * s - 1 - 6 * a := by linarith
    have hD := max_cases 0 (a - 6 * (1 - 4 * s + 7 * a))
    refine lt_of_le_of_lt ?_ hB
    refine profile_le_of_quarterBridge hP h420 hcap ha0 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hz ?_ (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [max_eq_right hξ]
      unfold B
      rcases hD with h | h <;> linarith [h.1]
    all_goals unfold B; rcases hD with h | h <;> linarith [h.1]


end Erdos361.Reciprocal
