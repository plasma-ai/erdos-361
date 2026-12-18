module

public import Erdos361.Exact.TenHighDefs
import Mathlib.Tactic.Linarith

/-!
# Eliminating the last two bands at seven tenths

The two partition constraints on each side and the transfer bounds
allow the auxiliary counts on bands four and five to cancel. Use
integrality separately for the two sides.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem ten_high_count_left {a b c d f : ℤ} {l m : ℕ}
    (h₂₄₅ : b + d + f ≤ 2) (h₁₅₅ : a + 2 * f ≤ 3)
    (h₁₃ : a + c ≤ d + l + 1) (h₂₂ : 2 * b ≤ d + l + 2)
    (h₂₃ : b + c ≤ f + m + 1) (h₁₄ : a + d ≤ f + m + 1) :
    a + b + c ≤ (l : ℤ) + m + 2 := by
  have h : 11 * (a + b + c) ≤ 5 * (l : ℤ) + 10 * m + 32 := by
    linarith only [h₂₄₅, h₁₅₅, h₁₃, h₂₂, h₂₃, h₁₄]
  omega

theorem ten_high_count_right {a b c d : ℤ} {e g h p : ℕ}
    (he : 2 * e ≤ p + 1)
    (h₂₂₃₃ : 2 * b + 2 * c + p ≤ 1) (h₁₂₃₄ : a + b + c + d + p ≤ -1)
    (h₁₃ : a + c + p ≤ d + h) (h₃ : c + 1 ≤ (g : ℤ)) (h₁₂ : a + b + p + 1 ≤ (g : ℤ)) :
    a + b + c + e + 2 ≤ (g : ℤ) + h := by
  have hb : 10 * (a + b + c) + 11 * p + 11 ≤ 10 * (g : ℤ) + 2 * h := by
    linarith only [h₂₂₃₃, h₁₂₃₄, h₁₃, h₃, h₁₂]
  omega

end Erdos361.Reciprocal
