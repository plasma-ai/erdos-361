module

public import Erdos361.Exact.TwoBandReflectedDefs
import Mathlib.Tactic.Linarith

/-! # Eliminating the third band and the empty pairs -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- For a multiple of eight, selecting the midpoint rules out the
last extra site on the lower side. -/
theorem two_band_reflected_left {A : Finset ℕ} {a b c : ℤ} {r V H : ℕ}
    (hr : r ≤ 1) (h₂₃₃ : b + 2 * c + 4 * r ≤ 3)
    (h₁₁₃₃ : 2 * a + 2 * c + 4 * r ≤ 5)
    (hm : r = 0 → 7 * V / 2 ∈ A → a + c ≤ 1 ∧ b ≤ 1)
    (h₁₂ : a + b ≤ c + H + 1) :
    a + b + r ≤ (H : ℤ) + twoBandE A V + 1 := by
  have h : 8 * (a + b) + 12 * r ≤ 17 + 6 * (H : ℤ) := by
    linarith only [h₂₃₃, h₁₁₃₃, h₁₂]
  unfold twoBandE
  split
  · rename_i hp
    by_cases h₀ : r = 0
    · obtain ⟨h₁₃, h₂⟩ := hm h₀ hp
      omega
    · omega
  · omega

/-- Both upper partitions use the same low terms. The two estimates
for the second band retain the full deficit when N is below 2V. -/
theorem two_band_reflected_right {a b c : ℤ} {e p G K V N : ℕ}
    (he : 2 * e ≤ p + 1)
    (h₁₃₃ : a + 2 * c + p ≤ 0) (h₂₂₃ : 2 * b + c + p ≤ 0)
    (h₁₂ : a + b + p ≤ c + K)
    (h₂ : 2 * (V : ℤ) + b ≤ (N : ℤ) + G)
    (h₁₁ : 2 * (V : ℤ) + 2 * a + p ≤ (N : ℤ) + G + 1) :
    a + b + e + ↑(2 * V - N) ≤ (G : ℤ) + K := by
  have hx : 3 * a + 2 * b + 3 * p ≤ 2 * (K : ℤ) := by linarith only [h₁₃₃, h₁₂]
  have hy : 7 * (a + b) + 8 * p ≤ 5 * (K : ℤ) := by linarith only [h₁₃₃, h₂₂₃, h₁₂]
  rcases le_total (2 * V) N with h | h <;> omega

end Erdos361.Reciprocal
