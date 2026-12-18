module

public import Erdos361.FourierEnergy
import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

namespace Erdos361

/-- A single rational score can be chosen for every input with the same prescribed accuracy. -/
theorem exists_rat_approx_fun {α : Type*} (f : α → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : α → ℚ, ∀ a, |f a - (g a : ℝ)| ≤ δ := by
  choose g hg using fun a => exists_rat_near (f a) hδ
  exact ⟨g, fun a => (hg a).le⟩

/-- Replacing a factor changes its normalized cyclic mean by at most its mean pointwise error. -/
theorem norm_mean_sub_le_l1 {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
    ‖(n : ℂ)⁻¹ * ∑ x, f x - (n : ℂ)⁻¹ * ∑ x, g x‖ ≤ (n : ℝ)⁻¹ * ∑ x, ‖f x - g x‖ := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, RCLike.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end Erdos361
