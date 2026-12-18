module

public import Erdos361.Exact.FourthLocalTwoDefs
import Mathlib.Tactic.Linarith

/-! # Eliminating bands three and four in the reflected count -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Taking the four-band partition three times and the three lower
transfers five, two and one times gives both shifts coefficient ten. -/
theorem fourth_local_two_count_left {a b c d : ℤ} {H K : ℕ}
    (h₁₂₃₄ : a + b + c + d ≤ 3)
    (h₁₂ : a + b ≤ c + H + 1) (h₁₃ : a + c ≤ d + K + 1)
    (h₂₂ : 2 * b ≤ d + K + 2) :
    a + b ≤ (H : ℤ) + K + 1 := by
  have h : 10 * (a + b) ≤ 18 + 5 * (H : ℤ) + 3 * K := by
    linarith only [h₁₂₃₄, h₁₂, h₁₃, h₂₂]
  omega

/-- The upper shifts are measured from the multiples of ⌊n/9⌋,
so the remainder 3r enters only in the partition 2 + 3 + 4. -/
theorem fourth_local_two_count_right {a b c d : ℤ} {r e p H K : ℕ}
    (he : 2 * e ≤ p + 1) (h₂₃₄ : b + c + d + p + 1 ≤ 3 * (r : ℤ))
    (h₁₂ : a + b + p ≤ c + H) (h₁₃ : a + c + p ≤ d + K) :
    a + b + e + 1 ≤ (r : ℤ) + H + K := by
  have h : 3 * (a + b) + 4 * p + 1 ≤ 3 * (r : ℤ) + 2 * H + K := by
    linarith only [h₂₃₄, h₁₂, h₁₃]
  have : e ≤ p := by omega
  omega

end Erdos361.Reciprocal
