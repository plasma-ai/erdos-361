module

public import Erdos361.Exact.TenProfileDefs
import Mathlib.Tactic.Linarith

/-!
# The three-block estimates cannot carry the prescribed mass

The estimate with no outer blocks bounds the mass of the top window.
For ten or more windows one further split suffices. The two smaller
sizes use both possible splits.
-/

@[expose] public section

namespace Erdos361.Reciprocal

theorem ten_scalar_end {k : ℕ} {a q M : ℝ} (hk : 8 ≤ k) (ha : 0 < a)
    (hM : 2 * (k : ℝ) * a ≤ 11 * M)
    (h : ∀ (m d : ℕ), 2 * m ≤ k → 1 ≤ d → (m = 0 ∨ 3 * d * (m + 3) ≤ 7 * k + 10) →
      4 * (d : ℝ) * M ≤ 4 * d * m * q + (d * ((k : ℝ) - 2 * m) + 2 * m) * (a - q)) :
    False := by
  rcases lt_or_ge k 10 with hf | hf
  · have h₁ := h 1 5 (by omega) (by decide) (Or.inr (by omega))
    have h₂ := h 2 4 (by omega) (by decide) (Or.inr (by omega))
    rcases show k = 8 ∨ k = 9 by omega with rfl | rfl <;>
      norm_num at h₁ h₂ hM <;> linarith only [h₁, h₂, hM, ha]
  have h₀ := h 0 1 (by omega) le_rfl (Or.inl rfl)
  have hq : 11 * q ≤ 3 * a := by
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    apply le_of_mul_le_mul_left _ hk'
    norm_num at h₀
    linarith only [h₀, hM]
  let m := (2 * k + 10) / 11
  have hd : 3 * 5 * (m + 3) ≤ 7 * k + 10 := by
    rcases show k = 10 ∨ k = 11 ∨ 12 ≤ k by omega with rfl | rfl | ht
    · unfold m; decide
    · unfold m; decide
    · unfold m
      omega
  have h₁ := h m 5 (by unfold m; omega) (by decide) (Or.inr hd)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  have hkm : 5 * (k : ℝ) ≤ 28 * m := by
    exact_mod_cast (show 5 * k ≤ 28 * m by unfold m; omega)
  norm_num at h₁
  linarith only [h₁, hM, mul_pos hm ha, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hkm)]

end Erdos361.Reciprocal
