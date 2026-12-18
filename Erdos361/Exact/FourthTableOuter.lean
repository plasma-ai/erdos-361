module

public import Erdos361.Exact.FourthSevenReal
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.SquareRootCases
import Erdos361.Exact.SquareRootFourth
import all Erdos361.Exact.MiddleCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The fourth-band estimate away from multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem fourth_seven_linear {s : ℝ} (hl : 1 / 5 < s) (hu : s < 37 / 150)
    {n X : ℕ} (hd : 60 ∣ n) (hn : 60 ≤ n) (hX : |(X : ℝ) - s * n| ≤ 2) :
    |((sevenCount X n + 3 : ℕ) : ℝ) - (2 * s - 1 / 6) / 7 * n| ≤ 4 ∧
    |((n / 2 - X + sevenCount X n + 1 : ℕ) : ℝ) - (10 / 21 - 5 * s / 7) * n| ≤ 3 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hX
  have hn' : (60 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : n ≤ 6 * X := by
    exact_mod_cast (show (n : ℝ) ≤ 6 * X by
      linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)])
  have h₂ : 2 * X ≤ n := by
    exact_mod_cast (show 2 * (X : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)])
  let R := sevenCount X n
  have hr : 12 * (X : ℝ) ≤ 42 * R + n + 72 ∧ 42 * (R : ℝ) + n ≤ 12 * X := by
    exact_mod_cast (show 12 * X ≤ 42 * R + n + 72 ∧ 42 * R + n ≤ 12 * X by
      unfold R sevenCount
      omega)
  have hh : 2 * ((n / 2 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 2 * (n / 2) = n by omega)
  constructor
  · rw [Nat.cast_add, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hlo, hr.1], by linarith only [hhi, hr.2]⟩
  · rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : X ≤ n / 2), Nat.cast_one]
    exact abs_le.mpr ⟨by linarith only [hhi, hh, hr.1], by linarith only [hlo, hh, hr.2]⟩

private theorem fourth_seven_estimate {s : ℝ} (hl : 1 / 5 < s) (hu : s < 37 / 150) :
    SquareRootBound s (fun n => 60 ∣ n ∧ ¬ 420 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 60 ∣ n ∧ ¬ 420 ∣ n) := by
  have he := fourth_seven_real hl (by linarith)
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{(2 * s - 1 / 6) / 7}, 4, ?_⟩
    filter_upwards [he, eventually_ge_atTop 60] with n h hn
    rintro ⟨hd, hp⟩
    have hx := h (fun _ => hp)
    simp only [ite_eq_left hd, ite_eq_left hu, Prod.mk.injEq] at hx
    refine ⟨(2 * s - 1 / 6) / 7, by simp, ?_⟩
    rw [hx.1]
    exact (fourth_seven_linear hl hu hd hn (Shared.abs_floor_sub_le (by linarith) n)).1
  · refine ⟨{10 / 21 - 5 * s / 7}, 3, ?_⟩
    filter_upwards [he, eventually_ge_atTop 60] with n h hn
    rintro ⟨hd, hp⟩
    have hx := h (fun _ => hp)
    simp only [ite_eq_left hd, ite_eq_left hu, Prod.mk.injEq] at hx
    have hN := Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
    rw [sub_sub_cancel] at hN
    refine ⟨10 / 21 - 5 * s / 7, by simp, ?_⟩
    rw [hx.2]
    exact (fourth_seven_linear hl hu hd hn hN).2

theorem square_root_fourth_off {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4) :
    SquareRootBound s (fun n => ¬ 420 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => ¬ 420 ∣ n) := by
  rcases le_or_gt (37 / 150) s with ht | ht
  · have h := square_root_fourth ht hu
    exact middle_merge_both h h (fun _ _ => Or.inl trivial)
  have hs : 0 < s := by linarith
  have hceil : ⌈1 / s⌉₊ = 5 := by
    rw [Nat.ceil_eq_iff (by decide), lt_div_iff₀ hs, div_le_iff₀ hs]
    norm_num
    constructor <;> linarith
  have hmin : s ≤ 1 - s := by linarith
  have h₁ := square_root_outer hs (by linarith)
  have h₂ := square_root_outer (show 0 < 1 - s by linarith) (by linarith)
  have hmod : outerModulus s = 60 := by
    rw [outerModulus, min_eq_left hmin, hceil]
    decide
  have hmod' : outerModulus (1 - s) = 60 := by
    rw [outerModulus, sub_sub_cancel, min_eq_right hmin, hceil]
    decide
  rw [hmod] at h₁
  rw [hmod'] at h₂
  refine middle_merge_both ⟨h₁, h₂⟩ (fourth_seven_estimate hl ht) ?_
  intro n hn
  by_cases hd : 60 ∣ n
  · exact Or.inr ⟨hd, hn⟩
  · exact Or.inl hd

end Erdos361.Reciprocal
