module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Comparison of three retained prefixes at the switch -/

@[expose] public section

namespace Erdos361.Reciprocal

set_option maxHeartbeats 800000 in
/-- A proposed period Y gives five alternative shell bounds. The
three equal windows determine which side of each shell is possible.
Replacing the middle window by a minimum period excludes the last case. -/
theorem eighth_join_four_compare {a Y p q r t : ℝ}
    (hl : 10 / 119 ≤ a) (hu : a ≤ 113 / 1250)
    (hy : 17 / 180 ≤ Y) (hy' : Y < 1 / 10)
    (ht : t ≤ 1 / 10) (ht' : t ≤ 23 / 60 - 2 * Y - a)
    (hq : q ≤ a / 8)
    (hp : 2 * p ≤ 23 / 60 - 2 * Y - Y - a ∨ p ≤ 1 / 11 - a ∨
      1 ≤ 11 * a + 2 * (23 / 60 - 2 * Y - Y - a - p))
    (hr : 2 * r ≤ t - a ∨ r ≤ 1 / 11 - a ∨ 1 ≤ 11 * a + 2 * (t - a - r))
    (h₀ : -13 / 60 + (Y + Y + 3 * a) / 2 ≤ p ∨
      17 / 60 - Y - (Y + 3 * a) / 2 ≤ p)
    (h₁ : -13 / 60 + (Y + Y + Y + 2 * a) / 2 ≤ p ∨
      17 / 60 - Y - (Y + Y + 2 * a) / 2 ≤ p)
    (h₂ : -13 / 60 + (a + a + 2 * Y + a) / 2 ≤ q ∨
      17 / 60 - a - (a + 2 * Y + a) / 2 ≤ q)
    (h₃ : -13 / 60 + (a + a + 3 * Y) / 2 ≤ q ∨
      17 / 60 - a - (a + 3 * Y) / 2 ≤ q)
    (h₄ : -13 / 60 + (Y + a + 3 * a) / 2 ≤ r ∨
      17 / 60 - Y - (a + 3 * a) / 2 ≤ r) : False := by
  rcases h₁ with h₁ | h₁
  · rcases hp with h | h | h <;> linarith
  rcases h₃ with h₃ | h₃
  · rcases hp with h | h | h <;> linarith
  rcases h₀ with h₀ | h₀
  · rcases hp with h | h | h <;> linarith
  rcases h₂ with h₂ | h₂
  · rcases hp with h | h | h <;> linarith
  rcases hp with hp | hp | hp
  · linarith
  all_goals
    rcases hr with hr | hr | hr <;> rcases h₄ with h₄ | h₄ <;> linarith

end Erdos361.Reciprocal
