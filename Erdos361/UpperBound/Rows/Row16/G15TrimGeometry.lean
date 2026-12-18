module

public import Erdos361.UpperBound.Rows.Row17.Reverse
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Nearest-period trimming and the retained-cutoff comparison for G15 -/

@[expose] public section

namespace Erdos361.Row16

/-- Number of removed least-period windows, rounded to the nearest integer. -/
noncomputable def g15TrimCount (s Y : ℝ) : ℕ :=
  ⌊(4 * s - 1) / Y + 1 / 2⌋₊

/-- The common nearest-period bounds, in physical units divided by the target. -/
theorem g15_nearest_geometry {s Y : ℝ} (hY : 0 < Y) (hD : 3 * Y / 2 ≤ 4 * s - 1) :
    let k := g15TrimCount s Y
    let A := s - (k : ℝ) * Y
    let T := 2 * s - ((k : ℝ) - 1) * Y
    2 ≤ k ∧
      1 - 3 * s - Y / 2 ≤ A ∧ A ≤ 1 - 3 * s + Y / 2 ∧
      A ≤ s - (4 / 5) * (4 * s - 1) ∧
      2 * T ≤ 1 + Y - (4 * s - 1) / 5 ∧ T - 3 * Y / 2 ≤ 1 - 2 * s := by
  let D := 4 * s - 1
  let q := D / Y + 1 / 2
  let k := g15TrimCount s Y
  have hDq : 3 / 2 ≤ D / Y := (le_div_iff₀ hY).mpr (by dsimp [D]; linarith only [hD])
  have hq : 0 ≤ q := by dsimp [q]; linarith only [hDq]
  have hk : 2 ≤ k := Nat.le_floor (by dsimp [q]; linarith only [hDq])
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le hq) hY.le
  have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) hY
  change (k : ℝ) * Y ≤ q * Y at hlo
  change q * Y < ((k : ℝ) + 1) * Y at hhi
  have hqY : q * Y = D + Y / 2 := by
    dsimp [q]
    rw [add_mul, div_mul_cancel₀ _ hY.ne']
    ring
  rw [hqY] at hlo hhi
  have hky := mul_le_mul_of_nonneg_right hkR hY.le
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 - 3 * s - Y / 2 ≤ s - (k : ℝ) * Y
    dsimp [D] at hlo
    linarith only [hlo]
  · change s - (k : ℝ) * Y ≤ 1 - 3 * s + Y / 2
    rw [add_mul, one_mul] at hhi
    dsimp [D] at hhi
    linarith only [hhi]
  · change s - (k : ℝ) * Y ≤ s - (4 / 5) * (4 * s - 1)
    rw [add_mul, one_mul] at hhi
    dsimp [D] at hhi
    linarith only [hhi, hky]
  · change 2 * (2 * s - ((k : ℝ) - 1) * Y) ≤ 1 + Y - (4 * s - 1) / 5
    rw [add_mul, one_mul] at hhi
    dsimp [D] at hhi
    linarith only [hhi, hky]
  · change 2 * s - ((k : ℝ) - 1) * Y - 3 * Y / 2 ≤ 1 - 2 * s
    rw [add_mul, one_mul] at hhi
    dsimp [D] at hhi
    linarith only [hhi]

/-- Cutoff range of the retained prefix in the first G15 strip. -/
theorem g15_nearest_lower {s Y : ℝ} (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 7 / 24)
    (hY : 0 < Y) (hY₁ : Y ≤ 1 / 15) :
    let A := s - (g15TrimCount s Y : ℝ) * Y
    11 / 120 ≤ A ∧ A ≤ 39 / 200 := by
  have h := g15_nearest_geometry hY (show 3 * Y / 2 ≤ 4 * s - 1 by linarith only [hY₁, hs₀])
  exact ⟨by linarith only [h.2.1, hs₁, hY₁], by linarith only [h.2.2.2.1, hs₀]⟩

/-- Cutoff range and slanted lower edge in the second G15 strip. -/
theorem g15_nearest_upper {s Y : ℝ} (hs₀ : 7 / 24 ≤ s) (hs₁ : s ≤ 8 / 27)
    (hY : 0 < Y) (hY₁ : Y ≤ 17 / 200) :
    let A := s - (g15TrimCount s Y : ℝ) * Y
    2 / 27 ≤ A ∧ A ≤ 19 / 120 ∧ s - (6 / 5) * (4 * s - 1) ≤ A := by
  have h := g15_nearest_geometry hY (show 3 * Y / 2 ≤ 4 * s - 1 by linarith only [hY₁, hs₀])
  have hA : s - (6 / 5) * (4 * s - 1) ≤ s - (g15TrimCount s Y : ℝ) * Y := by
    by_cases hk : g15TrimCount s Y = 2
    · rw [hk, Nat.cast_ofNat]
      linarith only [hY₁, hs₀]
    · have hk₀ : 3 ≤ g15TrimCount s Y := by have := h.1; omega
      have hk₁ : (3 : ℝ) ≤ g15TrimCount s Y := by exact_mod_cast hk₀
      have hk₂ := mul_le_mul_of_nonneg_right hk₁ hY.le
      linarith only [hk₂, h.2.1]
  exact ⟨by linarith only [hA, hs₁], by linarith only [h.2.2.2.1, hs₀], hA⟩

private theorem prefixCap_le_affine {A l u b c : ℝ} (hlu : l < u)
    (hl : l ≤ A) (hu : A ≤ u) (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1 / 4)
    (hc : 0 ≤ 1 - 15 / 16 * c)
    (hlf : 0 ≤ (b + c * l) * (1 + 15 / 16 * l) - l ^ 2)
    (huf : 0 ≤ (b + c * u) * (1 + 15 / 16 * u) - u ^ 2) :
    Row17.prefixCap A ≤ b + c * A := by
  let f (z : ℝ) := (b + c * z) * (1 + 15 / 16 * z) - z ^ 2
  have hlin : (u - l) * f A =
      (u - A) * f l + (A - l) * f u + (1 - 15 / 16 * c) * (u - l) * (A - l) * (u - A) := by
    dsimp [f]
    ring
  have hf : 0 ≤ f A := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlu)
    rw [hlin]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hlf)
      (mul_nonneg (sub_nonneg.mpr hl) huf))
      (mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hlu.le)) (sub_nonneg.mpr hl))
        (sub_nonneg.mpr hu))
  have hden : 0 < 1 + 15 / 16 * A := by linarith only [hA₀]
  have hden' : 1 + 15 / 16 * A ≤ 1 + A - A ^ 2 / 4 := by
    nlinarith only [mul_nonneg hA₀ (sub_nonneg.mpr hA₁)]
  unfold Row17.prefixCap
  refine (div_le_div_of_nonneg_left (sq_nonneg _) hden hden').trans ?_
  exact (div_le_iff₀ hden).mpr (sub_nonneg.mp hf)

/-- In the lower strip the single retained-prefix cap and the half pairs
already sum to the row benchmark. -/
theorem g15_lower_retained_comparison {s A : ℝ} (hs : 11 / 40 ≤ s)
    (hA₀ : 11 / 120 ≤ A) (hA₁ : A ≤ 39 / 200) :
    (s - A) / 4 + Row17.prefixCap A ≤ (2 * s - 1 / 6) / 7 := by
  have hp : Row17.prefixCap A ≤ -1 / 70 + (1 / 4) * A :=
    prefixCap_le_affine (l := 11 / 120) (u := 39 / 200) (by norm_num) hA₀ hA₁
      (by linarith only [hA₀]) (by linarith only [hA₁]) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hs, hp]

/-- In the upper strip the slanted edge controls the enlarged retained-prefix
cap, including equality at the bottom corner. -/
theorem g15_upper_retained_comparison {s A : ℝ} (hA₀ : 2 / 27 ≤ A) (hA₁ : A ≤ 19 / 120)
    (hAedge : s - (6 / 5) * (4 * s - 1) ≤ A) :
    (s - A) / 4 + max (Row17.prefixCap A) (A / 14) ≤ (2 * s - 1 / 6) / 7 := by
  have hp : Row17.prefixCap A ≤ -5 / 399 + (32 / 133) * A :=
    prefixCap_le_affine (l := 2 / 27) (u := 19 / 120) (by norm_num) hA₀ hA₁
      (by linarith only [hA₀]) (by linarith only [hA₁]) (by norm_num) (by norm_num) (by norm_num)
  have hm : max (Row17.prefixCap A) (A / 14) ≤ -5 / 399 + (32 / 133) * A :=
    max_le hp (by linarith only [hA₀])
  linarith only [hAedge, hm]

end Erdos361.Row16
