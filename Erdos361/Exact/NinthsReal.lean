module

public import Erdos361.Exact.NinthsExact
public import Erdos361.Exact.SquareRootBound
import all Erdos361.Exact.SquareRootHalf
import Erdos361.Exact.HalfCorrection
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The interval counts from four ninths to eleven twenty-fourths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Both integer roundings stay in the interval where the same
prefix classification applies, including the two endpoints. -/
theorem ninths_real {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 11 / 24) :
    ∀ᶠ n : ℕ in atTop, 4620 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊) ∧
      maximumSizeReal (1 - s) n = n / 6 + 1 := by
  filter_upwards [ninths_exact, eventually_ge_atTop 1260] with n h hn
  intro hd
  have hn' : (1260 : ℝ) ≤ n := by exact_mod_cast hn
  have hb {N : ℕ} (hN : |(N : ℝ) - s * n| ≤ 2) : 31 * n / 70 ≤ N ∧ 2 * N + 3 ≤ n := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hN
    have h₁ : 31 * n ≤ 70 * N := by
      exact_mod_cast (show 31 * (n : ℝ) ≤ 70 * N by
        linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)])
    have h₂ : 2 * N + 3 ≤ n := by
      exact_mod_cast (show 2 * (N : ℝ) + 3 ≤ n by
        linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)])
    exact ⟨by omega, h₂⟩
  have hm := hb (Shared.abs_floor_sub_le (show 0 ≤ s by linarith) n)
  have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  rw [sub_sub_cancel] at hN
  have hr := hb hN
  refine ⟨(h hd _ hm.1 hm.2).1, ?_⟩
  have he := (h hd _ hr.1 hr.2).2
  rw [show n - (n - ⌊(1 - s) * n⌋₊ - 1) - 1 = ⌊(1 - s) * n⌋₊ by omega] at he
  exact he

/-- Only the lower column has an initial segment contributing a
square-root term. -/
theorem square_root_ninths_of_counts {s : ℝ} {d : ℕ} (hd : 6 ∣ d)
    (hl : 4 / 9 ≤ s) (hu : s ≤ 11 / 24)
    (he : ∀ᶠ n : ℕ in atTop, d ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊) ∧
      maximumSizeReal (1 - s) n = n / 6 + 1) :
    SquareRootBound s (fun n => d ∣ n) ∧ SquareRootBound (1 - s) (fun n => d ∣ n) := by
  constructor
  · apply square_root_of_rows (by linarith) {1 / 6} 10
    filter_upwards [he, half_count_approx (show 1 / 3 < s by linarith)] with n h ha
    intro hn
    have h6 := hd.trans hn
    simp only [Finset.mem_singleton, exists_eq_left]
    apply half_row (by linarith)
    rw [(h hn).1]
    have hm : ⌊s * n⌋₊ ≤ n / 2 := by
      rw [← Nat.floor_div_eq_div (K := ℝ) n 2]
      apply Nat.floor_le_floor
      push_cast
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]
    simpa only [min_eq_left hm] using ha (by omega)
  · apply square_root_of_linear (by linarith)
    refine ⟨{1 / 6}, 1, ?_⟩
    filter_upwards [he] with n h
    intro hn
    have h6 := hd.trans hn
    refine ⟨1 / 6, by simp, ?_⟩
    have h₆ : 6 * ((n / 6 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 6 * (n / 6) = n by omega)
    rw [(h hn).2, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem square_root_ninths {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 11 / 24) :
    SquareRootBound s (fun n => 4620 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 4620 ∣ n) :=
  square_root_ninths_of_counts (by decide) hl hu (ninths_real hl hu)

end Erdos361.Reciprocal
