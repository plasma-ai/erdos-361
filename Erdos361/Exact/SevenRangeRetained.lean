module

public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.SevenRangeRetainedOrders
import Erdos361.Exact.SevenRangeRetainedSeven
import Erdos361.Exact.SevenRangeRetainedTail
import Mathlib.Tactic.Linarith

/-! # The strict retained-prefix bound on the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A competitive prefix with a deficit among the multiples of seven
cannot pay for the retained part and the remaining quarter charge. -/
theorem seven_range_retained {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s A : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s)
    (hA₁ : 1 - 3 * s ≤ A) (hA₂ : A ≤ 1 - 3 * s + 17 / 200) :
    P A + (s - A) / 4 < (2 * s - 1 / 6) / 7 := by
  by_contra! h
  obtain ⟨d, he, ht⟩ := seven_range_retained_tail hP hd hl hu hA₁ hA₂ h
  have hu : s ≤ 19 / 60 := by linarith
  apply hm.not_gt
  by_cases hd7 : d = 7
  · subst d
    exact seven_range_retained_seven hP ha hl hu h7 (by simpa [Row16.floorRetainedHeight] using ht)
  rw [Row16.floorRetainedHeight, ite_eq_right hd7] at ht
  rcases seven_range_retained_orders hP hd hl hu (he.resolve_left hd7) ht with hlt | ⟨_, ht7⟩
  · exact hlt
  exact seven_range_retained_seven hP ha hl hu h7 ht7

end Erdos361.Reciprocal
