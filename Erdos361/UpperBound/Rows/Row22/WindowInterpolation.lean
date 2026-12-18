module

public import Erdos361.UpperBound.Rows.Row22.WindowCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Four-corner interpolation in the window cells -/

@[expose] public section

namespace Erdos361.Row22

/-- Interpolate first in the scale and then in the cutoff. -/
noncomputable def rectangleMix (θ η v₀₀ v₀₁ v₁₀ v₁₁ : ℝ) : ℝ :=
  θ * (η * v₀₀ + (1 - η) * v₀₁) + (1 - θ) * (η * v₁₀ + (1 - η) * v₁₁)

private theorem mix_le {θ x₀ x₁ y₀ y₁ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) : θ * x₀ + (1 - θ) * x₁ ≤ θ * y₀ + (1 - θ) * y₁ :=
  add_le_add (mul_le_mul_of_nonneg_left h₀ hθ₀) (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ₁))

/-- Bounds at the four corners imply the bound on their interpolation. -/
theorem rectangleMix_mono {θ η v₀₀ v₀₁ v₁₀ v₁₁ w₀₀ w₀₁ w₁₀ w₁₁ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (h₀₀ : v₀₀ ≤ w₀₀) (h₀₁ : v₀₁ ≤ w₀₁) (h₁₀ : v₁₀ ≤ w₁₀) (h₁₁ : v₁₁ ≤ w₁₁) :
    rectangleMix θ η v₀₀ v₀₁ v₁₀ v₁₁ ≤ rectangleMix θ η w₀₀ w₀₁ w₁₀ w₁₁ :=
  mix_le hθ₀ hθ₁ (mix_le hη₀ hη₁ h₀₀ h₀₁) (mix_le hη₀ hη₁ h₁₀ h₁₁)

/-- An affine function has exactly its four-corner interpolation. -/
theorem affine_rectangleMix {θ η s a lo hi : ℝ}
    (hs : s = θ * (91 / 240) + (1 - θ) * (27 / 70)) (ha : a = η * lo + (1 - η) * hi)
    (b c d : ℝ) : b + c * s + d * a =
      rectangleMix θ η (b + c * (91 / 240) + d * lo) (b + c * (91 / 240) + d * hi)
        (b + c * (27 / 70) + d * lo) (b + c * (27 / 70) + d * hi) := by
  rw [hs, ha, rectangleMix]
  ring

/-- The positive part of an affine cost is bounded by its four corner values. -/
theorem max_zero_rectangleMix {θ η x₀₀ x₀₁ x₁₀ x₁₁ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    max 0 (rectangleMix θ η x₀₀ x₀₁ x₁₀ x₁₁) ≤
      rectangleMix θ η (max 0 x₀₀) (max 0 x₀₁) (max 0 x₁₀) (max 0 x₁₁) := by
  refine max_le ?_ (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))
  have h := rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁
    (le_max_left 0 x₀₀) (le_max_left 0 x₀₁) (le_max_left 0 x₁₀) (le_max_left 0 x₁₁)
  simpa only [rectangleMix, mul_zero, add_zero] using h

/-- Four corner checks bound the positive part of an affine window cost. -/
theorem positivePart_rectangleMix {θ η s a lo hi : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hs : s = θ * (91 / 240) + (1 - θ) * (27 / 70)) (ha : a = η * lo + (1 - η) * hi)
    (b c d : ℝ) :
    max 0 (b + c * s + d * a) ≤
      rectangleMix θ η (max 0 (b + c * (91 / 240) + d * lo)) (max 0 (b + c * (91 / 240) + d * hi))
        (max 0 (b + c * (27 / 70) + d * lo)) (max 0 (b + c * (27 / 70) + d * hi)) := by
  rw [affine_rectangleMix hs ha]
  exact max_zero_rectangleMix hθ₀ hθ₁ hη₀ hη₁

/-- Interpolating the benchmark at the cutoff endpoints recovers the entire ramp. -/
theorem rectangleMix_le_ramp {θ η s v₀₀ v₀₁ v₁₀ v₁₁ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hs : s = θ * (91 / 240) + (1 - θ) * (27 / 70))
    (h₀₀ : v₀₀ ≤ 1 / 12) (h₀₁ : v₀₁ ≤ 1 / 12) (h₁₀ : v₁₀ ≤ 3 / 35) (h₁₁ : v₁₁ ≤ 3 / 35) :
    rectangleMix θ η v₀₀ v₀₁ v₁₀ v₁₁ ≤ (4 * s - 3 / 5) / 11 := by
  refine (rectangleMix_mono hθ₀ hθ₁ hη₀ hη₁ h₀₀ h₀₁ h₁₀ h₁₁).trans_eq ?_
  rw [hs, rectangleMix]
  ring

/-- The moving Lev cost at an affine height is bounded by its four corner values. -/
theorem windowLev_rectangleMix {θ η s a lo hi : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hs : s = θ * (91 / 240) + (1 - θ) * (27 / 70)) (ha : a = η * lo + (1 - η) * hi)
    (b c d : ℝ) :
    windowLev s (b + c * s + d * a) ≤
      rectangleMix θ η (windowLev (91 / 240) (b + c * (91 / 240) + d * lo))
        (windowLev (91 / 240) (b + c * (91 / 240) + d * hi))
        (windowLev (27 / 70) (b + c * (27 / 70) + d * lo))
        (windowLev (27 / 70) (b + c * (27 / 70) + d * hi)) := by
  let t (r x : ℝ) := b + c * r + d * x
  change windowLev s (t s a) ≤ _
  have hscale {r : ℝ} (hr₁ : 91 / 240 ≤ r) (hr₂ : r ≤ 27 / 70) :
      windowLev r (t r a) ≤ η * windowLev r (t r lo) + (1 - η) * windowLev r (t r hi) := by
    have hc : η * r + (1 - η) * r = r := by ring
    have ht : η * t r lo + (1 - η) * t r hi = t r a := by rw [ha]; dsimp only [t]; ring
    simpa only [hc, ht] using windowLev_mix (t := t r lo) (u := t r hi) hr₁ hr₂ hr₁ hr₂ hη₀
      (sub_nonneg.mpr hη₁) (by ring : η + (1 - η) = 1)
  have ht : θ * t (91 / 240) a + (1 - θ) * t (27 / 70) a = t s a := by
    rw [hs]
    dsimp only [t]
    ring
  have h := windowLev_mix (s := 91 / 240) (r := 27 / 70)
    (t := t (91 / 240) a) (u := t (27 / 70) a)
    le_rfl (by norm_num) (by norm_num) le_rfl hθ₀ (sub_nonneg.mpr hθ₁)
    (by ring : θ + (1 - θ) = 1)
  rw [← hs, ht] at h
  exact h.trans (mix_le hθ₀ hθ₁ (hscale le_rfl (by norm_num)) (hscale (by norm_num) le_rfl))

end Erdos361.Row22
