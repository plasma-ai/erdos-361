module

public import Erdos361.Exact.OuterReal
import Mathlib.Tactic.Linarith

/-! # Bounded corrections in the strict outer ranges -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Integer division by at least two absorbs half the cutoff error
and costs at most one more site for rounding. -/
private theorem outer_div_approx {q M : ℕ} {x : ℝ} (hq : 2 ≤ q) (hM : |(M : ℝ) - x| ≤ 2) :
    |((M / q : ℕ) : ℝ) - x / q| ≤ 2 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlo : (q : ℝ) * (M / q : ℕ) ≤ M := by exact_mod_cast Nat.mul_div_le M q
  have hhi : (M : ℝ) < q * (((M / q : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ M (show 0 < q by omega)
  rw [abs_le] at hM ⊢
  constructor
  · rw [le_sub_comm, div_le_iff₀ hq0]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hq0]
    linarith

/-- Each possible least nondivisor contributes one slope. The reflected
prefix ends one site below the complement of the original cutoff. -/
theorem outer_approx {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∃ S : Finset ℝ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ¬ outerModulus c ∣ n →
      ∃ a ∈ S, |(maximumSizeReal c n : ℝ) - a * n| ≤ C := by
  let K := ⌈1 / min c (1 - c)⌉₊
  let slope (q : ℕ) : ℝ := if c ≤ 1 / 2 then c / q else c - 1 / 2 + (1 - c) / q
  refine ⟨(Finset.Icc 2 K).image slope, (K : ℝ) + 4, ?_⟩
  filter_upwards [outer_real_exact hc hu] with n he
  intro h
  let q := leastNondivisor n
  have hq : 2 ≤ q := two_le_leastNondivisor n
  have hk : q ≤ K := by
    by_contra! hlarge
    apply h
    rw [outerModulus, Finset.lcm_dvd_iff]
    intro d hd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hd
    exact dvd_of_lt_leastNondivisor hlo (hhi.trans_lt hlarge)
  refine ⟨slope q, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hq, hk⟩), ?_⟩
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (q : ℝ) ≤ K := by exact_mod_cast hk
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  rw [he h]
  by_cases hl : c ≤ 1 / 2
  · simp only [outerValue, slope, hl, ite_true]
    rw [Nat.cast_sub (hq.trans (Nat.le_add_left q (M / q))), Nat.cast_add, Nat.cast_ofNat,
      div_mul_eq_mul_div]
    have hd := abs_le.mp (outer_div_approx hq (Shared.abs_floor_sub_le hc.le n))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hm : n < 2 * M + 2 := by
      have hlo := mul_le_mul_of_nonneg_right (le_of_not_ge hl) (Nat.cast_nonneg (α := ℝ) n)
      have hhi : c * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      exact_mod_cast (show (n : ℝ) < 2 * M + 2 by linarith)
    have hN : |(N : ℝ) - (1 - c) * n| ≤ 2 := Shared.abs_reflectedCutoff_sub_le hc.le hu.le n
    have hd := abs_le.mp (outer_div_approx hq hN)
    have hh : |((n / 2 : ℕ) : ℝ) - (n : ℝ) / 2| ≤ 2 := by
      simpa using outer_div_approx (q := 2) (M := n) (x := n) (by decide) (by simp)
    simp only [outerValue, slope, hl, ite_false]
    rw [Nat.cast_add, Nat.cast_sub (show N ≤ n / 2 by omega), add_mul, div_mul_eq_mul_div]
    rw [abs_le] at hh hN
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
