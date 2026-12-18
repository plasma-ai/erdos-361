module

public import Erdos361.Exact.HalfResidues
import Mathlib.Tactic.Linarith

/-! # Bounded corrections for targets not divisible by six -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- For even targets the two linear expressions agree at one half,
where the exact count has its own rounding rule. -/
theorem residue_approx {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∀ᶠ n : ℕ in atTop, ¬ 6 ∣ n →
      |(maximumSizeReal c n : ℝ) -
        (if ¬ 2 ∣ n then c / 2 else max (c / 3) (2 * c / 3 - 1 / 6)) * n| ≤ 5 := by
  filter_upwards [residue_exact hc hu, eventually_gt_atTop 0] with n h hn
  intro h6
  let M := ⌊c * n⌋₊
  let F := maximumSizeReal c n
  have hF : F = residueValue c n := h h6
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : (M : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg hc.le hn'.le)
  have hhi : c * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h2 : 2 ∣ n
  · simp only [residueValue, h2, not_true_eq_false, ite_false] at hF ⊢
    rcases lt_trichotomy c (1 / 2) with hl | he | hr
    · rw [ite_eq_left hl] at hF
      rw [max_eq_left (by linarith)]
      have hb : (M : ℝ) ≤ 3 * F ∧ 3 * (F : ℝ) ≤ M + 3 := by
        exact_mod_cast (show M ≤ 3 * F ∧ 3 * F ≤ M + 3 by omega)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right he.not_lt, ite_eq_left he] at hF
      subst c
      rw [max_eq_left (by linarith)]
      have hb : (n : ℝ) ≤ 6 * F ∧ 6 * (F : ℝ) ≤ n + 10 := by
        exact_mod_cast (show n ≤ 6 * F ∧ 6 * F ≤ n + 10 by omega)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hr.not_gt, ite_eq_right hr.ne'] at hF
      rw [max_eq_right (by linarith)]
      have hm : M < n := by
        exact_mod_cast (show (M : ℝ) < n by linarith [mul_lt_mul_of_pos_right hu hn'])
      have hm' : n < 2 * M + 2 := by
        exact_mod_cast (show (n : ℝ) < 2 * M + 2 by linarith [mul_lt_mul_of_pos_right hr hn'])
      have hb : 4 * (M : ℝ) ≤ 6 * F + n ∧ 6 * (F : ℝ) + n ≤ 4 * M + 4 := by
        exact_mod_cast (show 4 * M ≤ 6 * F + n ∧ 6 * F + n ≤ 4 * M + 4 by omega)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [residueValue, h2, not_false_eq_true, ite_true] at hF ⊢
    have hb : 2 * (F : ℝ) ≤ M ∧ (M : ℝ) ≤ 2 * F + 1 := by
      exact_mod_cast (show 2 * F ≤ M ∧ M ≤ 2 * F + 1 by omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
