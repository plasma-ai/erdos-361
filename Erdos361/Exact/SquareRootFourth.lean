module

public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FourthSevenReal
import Erdos361.Exact.OuterCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The square-root correction from 37/150 to one quarter and its reflection -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Rounding the endpoint and adding five change the triangular
budget by at most nine. -/
private theorem fourth_count_approx {c : ℝ} (hl : 1 / 5 < c) (hu : c < 1 / 4)
    {n : ℕ} (hd : 60 ∣ n) :
    |((⌊c * n⌋₊ - n / 5 + 2 + triangularInverse (n - 4 * ⌊c * n⌋₊ + 5) : ℕ) : ℝ) -
      (intervalSlope c * n + intervalRoot c n)| ≤ 9 := by
  have hc : 0 < c := by linarith
  have hk : ⌊1 / c⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hc, div_lt_iff₀ hc]
    norm_num
    constructor <;> linarith
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h5 : ((n / 5 : ℕ) : ℝ) = 1 / 5 * n := by
    linarith [show 5 * ((n / 5 : ℕ) : ℝ) = n by exact_mod_cast (show 5 * (n / 5) = n by omega)]
  have hM : n / 5 ≤ ⌊c * n⌋₊ :=
    Nat.le_floor (h5.le.trans (mul_le_mul_of_nonneg_right hl.le hn))
  have hlo := Nat.floor_le (mul_nonneg hc.le hn)
  have hhi := Nat.lt_floor_add_one (c * n)
  have h4 : 4 * ⌊c * n⌋₊ ≤ n := by
    exact_mod_cast (show 4 * (⌊c * n⌋₊ : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le hn])
  have hx : 0 ≤ (1 - 4 * c) * n := mul_nonneg (by linarith) hn
  have hgap : |((n - 4 * ⌊c * n⌋₊ + 5 : ℕ) : ℝ) - (1 - 4 * c) * n| ≤ 9 := by
    rw [Nat.cast_add, Nat.cast_sub h4, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp (triangularInverse_approx hx hgap)
  have hs : Real.sqrt (2 * 9) ≤ 5 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hM, Nat.cast_ofNat, h5,
    intervalSlope, intervalRoot, hk, Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The interval counts on multiples of sixty suffice for both cutoffs.
The other targets are covered by the outer formulas. -/
theorem square_root_fourth_of_interval {c : ℝ} (hl : 1 / 5 < c) (hu : c < 1 / 4)
    (he : ∀ᶠ n : ℕ in atTop, 60 ∣ n →
      maximumSizeReal c n = ⌊c * n⌋₊ - n / 5 + 2 + triangularInverse (n - 4 * ⌊c * n⌋₊ + 5) ∧
      maximumSizeReal (1 - c) n = 3 * n / 10 + 1) :
    SquareRootBound c (fun _ => True) ∧ SquareRootBound (1 - c) (fun _ => True) := by
  have hc : 0 < c := by linarith
  have ht : 0 < 1 - c := by linarith
  have hceil : ⌈1 / c⌉₊ = 5 := by
    rw [Nat.ceil_eq_iff (by decide), lt_div_iff₀ hc, div_le_iff₀ hc]
    norm_num
    constructor <;> linarith
  have hmin : c ≤ 1 - c := by linarith
  have hmod : outerModulus c = 60 := by
    rw [outerModulus, min_eq_left hmin, hceil]
    decide
  have hmod' : outerModulus (1 - c) = 60 := by
    rw [outerModulus, sub_sub_cancel, min_eq_right hmin, hceil]
    decide
  constructor
  · obtain ⟨S, C, ho⟩ := outer_approx hc (by linarith)
    rw [hmod] at ho
    apply square_root_of_rows hc S (max C 9)
    filter_upwards [he, ho] with n h hout
    intro _
    by_cases hd : 60 ∣ n
    · refine Or.inr ⟨by linarith, ?_⟩
      rw [(h hd).1]
      exact (fourth_count_approx hl hu hd).trans (le_max_right _ _)
    · obtain ⟨a, ha, hb⟩ := hout hd
      exact Or.inl ⟨a, ha, hb.trans (le_max_left _ _)⟩
  · obtain ⟨S, C, ho⟩ := outer_approx ht (by linarith)
    rw [hmod'] at ho
    apply square_root_of_linear ht
    refine ⟨insert (3 / 10) S, max C 1, ?_⟩
    filter_upwards [he, ho] with n h hout
    intro _
    by_cases hd : 60 ∣ n
    · refine ⟨3 / 10, Finset.mem_insert_self _ _, le_trans ?_ (le_max_right _ _)⟩
      have h10 : 10 * ((3 * n / 10 : ℕ) : ℝ) = 3 * n := by
        exact_mod_cast (show 10 * (3 * n / 10) = 3 * n by omega)
      rw [(h hd).2, Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨a, ha, hb⟩ := hout hd
      exact ⟨a, Finset.mem_insert_of_mem ha, hb.trans (le_max_left _ _)⟩

/-- The two-term estimate holds on all target classes from the
order-seven transition up to one quarter and at the reflected cutoffs. -/
theorem square_root_fourth {c : ℝ} (hl : 37 / 150 ≤ c) (hu : c < 1 / 4) :
    SquareRootBound c (fun _ => True) ∧ SquareRootBound (1 - c) (fun _ => True) := by
  apply square_root_fourth_of_interval (by linarith) hu
  filter_upwards [fourth_interval_real] with n h
  exact fun hd => h hd c hl hu.le

end Erdos361.Reciprocal
