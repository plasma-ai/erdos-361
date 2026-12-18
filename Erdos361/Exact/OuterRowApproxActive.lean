module

public import Erdos361.Exact.OuterTableRows
public import Erdos361.Exact.SquareRootLower
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Estimates for the interval row on an open outer band -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Rounding the cutoff and allowing for distinct summands changes
the triangular budget by at most k² + k + 1. -/
theorem outer_row_active {k n : ℕ} {s : ℝ} (hk : 6 ≤ k)
    (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ)) (ht : OuterTarget k n) :
    |(outerActiveLow k ⌊s * n⌋₊ n : ℝ) - (intervalSlope s * n + intervalRoot s n)| ≤
      4 * (k : ℝ) + 20 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < s := lt_trans (by positivity) hl
  have hks : (k : ℝ) * s < 1 := by simpa only [mul_comm] using (lt_div_iff₀ hk').mp hu
  have hfloor : ⌊1 / s⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hs, div_lt_iff₀ hs]
    exact ⟨hks.le, by simpa only [mul_comm] using (div_lt_iff₀ (by positivity)).mp hl⟩
  let N := ⌊s * n⌋₊
  let z := n - k * N + (k - 1) * k / 2 - 1
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hd : ((n / (k + 1) : ℕ) : ℝ) = 1 / ((k : ℝ) + 1) * n := by
    rw [Nat.cast_div (ht _ (Nat.succ_pos k) le_rfl) (by positivity), Nat.cast_add_one,
      div_mul_eq_mul_div, one_mul]
  have hN : n / (k + 1) ≤ N :=
    Nat.le_floor (hd.le.trans (mul_le_mul_of_nonneg_right hl.le hn))
  have hlo : (N : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs.le hn)
  have hhi : s * n < N + (1 : ℝ) := Nat.lt_floor_add_one _
  have hx : 0 ≤ (1 - k * s) * n := mul_nonneg (sub_nonneg.mpr hks.le) hn
  have hkN : k * N ≤ n := by
    exact_mod_cast (show (k : ℝ) * N ≤ n by
      linarith only [hx, mul_le_mul_of_nonneg_left hlo hk'.le])
  have hz₁ : (n : ℝ) ≤ k * (N : ℝ) + z + 1 := by
    exact_mod_cast (show n ≤ k * N + z + 1 by unfold z; omega)
  have hz₂ : (k : ℝ) * N + z ≤ n + (k : ℝ) * k := by
    have h := Nat.mul_le_mul_right k (Nat.sub_le k 1)
    exact_mod_cast (show k * N + z ≤ n + k * k by unfold z; omega)
  have hgap : |(z : ℝ) - (1 - k * s) * n| ≤ (k : ℝ) ^ 2 + k + 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [hz₁, mul_le_mul_of_nonneg_left hlo hk'.le, sq_nonneg (k : ℝ), hk']
    · linarith only [hz₂, mul_lt_mul_of_pos_left hhi hk']
  obtain ⟨h₁, h₂⟩ := abs_le.mp (triangularInverse_approx hx hgap)
  have hr : Real.sqrt (2 * ((k : ℝ) ^ 2 + k + 1)) ≤ 2 * k + 2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    linarith only [sq_nonneg (k : ℝ), hk']
  have hb : (((k + 1) / 2 : ℕ) : ℝ) ≤ k + 1 := by
    exact_mod_cast (show (k + 1) / 2 ≤ k + 1 by omega)
  rw [outerActiveLow, Nat.cast_add, Nat.cast_add, Nat.cast_sub hN, hd,
    intervalSlope, intervalRoot, hfloor]
  exact abs_le.mpr ⟨by linarith only [h₁, hr, hhi, hk', Nat.cast_nonneg (α := ℝ) ((k + 1) / 2)],
    by linarith only [h₂, hr, hlo, hb, hk']⟩

/-- At a moving cutoff the interval alone gives the lower bound.
The reflected count has only the rounding error and one extra site. -/
theorem outer_row_active_lower {k N n : ℕ} {s : ℝ} (hk : 6 ≤ k)
    (hl : n / (k + 1) ≤ N) (hu : N ≤ n / 2) :
    (s - 1 / ((k : ℝ) + 1)) * n ≤ (outerActiveLow k N n : ℝ) + |(N : ℝ) - s * n| + 1 ∧
    |((n / 2 - n / (k + 1) + 1 : ℕ) : ℝ) -
      (((n / 2 - N : ℕ) : ℝ) + (s - 1 / ((k : ℝ) + 1)) * n)| ≤ |(N : ℝ) - s * n| + 2 := by
  have hd : n / (k + 1) ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
  have hlo : ((n / (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (k + 1 : ℕ) := Nat.cast_div_le
  have hhi : (n : ℝ) / (k + 1 : ℕ) < ((n / (k + 1) : ℕ) : ℝ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.lt_floor_add_one _
  rw [Nat.cast_add_one] at hlo hhi
  obtain ⟨h₁, h₂⟩ := abs_le.mp (le_refl |(N : ℝ) - s * n|)
  rw [sub_mul, div_mul_eq_mul_div, one_mul]
  constructor
  · have h : ((N - n / (k + 1) : ℕ) : ℝ) ≤ outerActiveLow k N n := by
      exact_mod_cast (show N - n / (k + 1) ≤ outerActiveLow k N n by unfold outerActiveLow; omega)
    rw [Nat.cast_sub hl] at h
    linarith only [h, hlo, h₁]
  · rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_one, Nat.cast_sub hu]
    exact abs_le.mpr ⟨by linarith only [h₁, hlo], by linarith only [h₂, hhi]⟩

end Erdos361.Reciprocal
