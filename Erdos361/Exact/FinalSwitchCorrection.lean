module

public import Erdos361.Exact.FinalSwitchLower
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.HalfCorrection
import Erdos361.Exact.FinalSwitchApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The correction at the last two switches from the matching upper bounds -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem final_bands_approx {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    {n : ℕ} (hd : 420 ∣ n) (hn : 1000 ≤ n) :
    |((n / 2 - (n - ⌊(1 - s) * n⌋₊ - 1) + 3 * n / 28 + 2 : ℕ) : ℝ) -
      (1 / 2 - s + 3 / 28) * n| ≤ 10 := by
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  have h := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  rw [sub_sub_cancel] at h
  have hN : N ≤ n / 2 := by
    have hlow : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have htop := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)
    have ht : 2 * N ≤ n := by
      exact_mod_cast (show 2 * (N : ℝ) ≤ n by unfold N; linarith [(abs_le.mp h).2])
    omega
  have h2 : 2 * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast (show 2 * (n / 2) = n by omega)
  have h28 : 28 * ((3 * n / 28 : ℕ) : ℝ) = 3 * n := by
    exact_mod_cast (show 28 * (3 * n / 28) = 3 * n by omega)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hN, Nat.cast_ofNat]
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The correction on any subfamily of multiples specified by a divisor. -/
theorem square_root_final_of_upper_on {s : ℝ} {q : ℕ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hq : 420 ∣ q)
    (hupper : ∀ᶠ n : ℕ in atTop, q ∣ n →
      maximumSizeReal s n ≤ (finalSwitchCounts s n).1 ∧
      maximumSizeReal (1 - s) n ≤ (finalSwitchCounts s n).2) :
    SquareRootBound s (fun n => q ∣ n) ∧ SquareRootBound (1 - s) (fun n => q ∣ n) := by
  classical
  have he : ∀ᶠ n : ℕ in atTop, q ∣ n →
      maximumSizeReal s n = (finalSwitchCounts s n).1 ∧
      maximumSizeReal (1 - s) n = (finalSwitchCounts s n).2 := by
    filter_upwards [hupper, eventually_ge_atTop 1000] with n h hn
    intro hd
    obtain ⟨h₁, h₂⟩ := final_switch_lower hl hu (hq.trans hd) hn
    exact ⟨le_antisymm (h hd).1 h₁, le_antisymm (h hd).2 h₂⟩
  constructor
  · apply square_root_of_rows (by linarith) {3 / 28, (5 * s - 1) / 11} 10
    filter_upwards [he, half_count_approx (by linarith : 1 / 3 < s),
      eventually_ge_atTop 1000] with n heq hhalf hn
    intro hd
    have h420 := hq.trans hd
    have hf := Nat.floor_le (mul_nonneg (show 0 ≤ s by linarith) (Nat.cast_nonneg n))
    have hM : ⌊s * n⌋₊ ≤ n / 2 := by
      have := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)
      have ht : 2 * ⌊s * n⌋₊ ≤ n := by
        exact_mod_cast (show 2 * (⌊s * n⌋₊ : ℝ) ≤ n by linarith)
      omega
    have hk : ⌊1 / s⌋₊ = 2 := by
      have hs : 0 < s := by linarith
      rw [Nat.floor_eq_iff (one_div_pos.mpr hs).le, le_div_iff₀ hs, div_lt_iff₀ hs]
      norm_num
      constructor <;> linarith
    have hi := hhalf (by omega)
    rw [min_eq_left hM, min_eq_left (by linarith : s ≤ 1 / 2)] at hi
    have h28 : 28 * ((3 * n / 28 : ℕ) : ℝ) = 3 * n := by
      exact_mod_cast (show 28 * (3 * n / 28) = 3 * n by omega)
    have hb : |((3 * n / 28 + 3 : ℕ) : ℝ) - 3 / 28 * n| ≤ 10 := by
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [(heq hd).1, intervalRoot, intervalSlope, hk, Nat.cast_ofNat,
      show (2 : ℝ) + 1 = 3 by norm_num, finalSwitchCounts]
    split_ifs
    · exact Or.inl ⟨3 / 28, by simp, hb⟩
    · exact Or.inr ⟨by linarith, hi⟩
    · exact Or.inr ⟨by linarith, hi⟩
    · exact Or.inl ⟨3 / 28, by simp, hb⟩
    · exact Or.inl ⟨(5 * s - 1) / 11, by simp, (final_eleven_approx hl hu h420 hn).1⟩
  · apply square_root_of_linear (by linarith)
    refine ⟨{1 / 6, 1 / 2 - s + 3 / 28, (6 * (1 - s) - 3 / 2) / 11}, 10, ?_⟩
    filter_upwards [he, eventually_ge_atTop 1000] with n heq hn
    intro hd
    have h420 := hq.trans hd
    have h6 : 6 * ((n / 6 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 6 * (n / 6) = n by omega)
    have hb := final_bands_approx hl hu h420 hn
    rw [(heq hd).2, finalSwitchCounts]
    split_ifs
    · exact ⟨1 / 2 - s + 3 / 28, by simp, hb⟩
    · refine ⟨1 / 6, by simp, ?_⟩
      simp only [Nat.cast_add, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨1 / 6, by simp, ?_⟩
      simp only [Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact ⟨1 / 2 - s + 3 / 28, by simp, hb⟩
    · exact ⟨(6 * (1 - s) - 3 / 2) / 11, by simp, (final_eleven_approx hl hu h420 hn).2⟩

/-- Only the upper bounds are assumed. The witnesses give the reverse
inequalities, even at the switch with different winners in the two columns. -/
theorem square_root_final_of_upper {s : ℝ} (hl : 3 / 7 < s) (hu : s < 4 / 9)
    (hupper : ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n ≤ (finalSwitchCounts s n).1 ∧
      maximumSizeReal (1 - s) n ≤ (finalSwitchCounts s n).2) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
  exact square_root_final_of_upper_on hl hu dvd_rfl hupper

end Erdos361.Reciprocal
