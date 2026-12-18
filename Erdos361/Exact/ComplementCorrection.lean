module

public import Erdos361.Exact.ComplementExact
import Erdos361.Exact.OuterCorrection
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-! # Bounded corrections at complementary reciprocal cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- One slope supplements the outer slopes. When every integer
through k divides the target, the first interval site differs
from n / (k + 1) by at most one. -/
theorem complement_approx (k : ℕ) (hk : 3 ≤ k) :
    ∃ S : Finset ℝ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ a ∈ S,
      |(maximumSizeReal (1 - 1 / (k : ℝ)) n : ℝ) - a * n| ≤ C := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hs : 1 / (k : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hk0 (by norm_num)]
    linarith
  have hc : 0 < 1 - 1 / (k : ℝ) := by linarith
  have hu : 1 - 1 / (k : ℝ) < 1 := sub_lt_self _ (one_div_pos.mpr hk0)
  obtain ⟨S, C, ho⟩ := outer_approx hc hu
  let a : ℝ := 1 / 2 - 1 / (k + 1 : ℕ)
  refine ⟨insert a S, max C 2, ?_⟩
  filter_upwards [ho, maximumSizeReal_complement_exact k hk, eventually_ge_atTop 4]
    with n hout he hn
  by_cases hq : leastNondivisor n ≤ k
  · have hm : ¬ outerModulus (1 - 1 / (k : ℝ)) ∣ n := by
      rw [outer_modulus_iff hc hu (by omega), sub_sub_cancel, min_eq_right (by linarith)]
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ hk0]
      linarith [show (leastNondivisor n : ℝ) ≤ k by exact_mod_cast hq]
    obtain ⟨b, hb, h⟩ := hout hm
    exact ⟨b, Finset.mem_insert_of_mem hb, h.trans (le_max_left _ _)⟩
  refine ⟨a, Finset.mem_insert_self _ _, le_trans ?_ (le_max_right _ _)⟩
  have hd : n = k * (n / k) :=
    (Nat.mul_div_cancel' (dvd_of_lt_leastNondivisor (by omega) (by omega))).symm
  have hstart : n / (k + 1) ≤ complementStart k n ∧
      complementStart k n ≤ n / (k + 1) + 1 := by
    unfold complementStart
    split <;> omega
  have hsmall : n / (k + 1) ≤ n / 4 := Nat.div_le_div_left (by omega) (by omega)
  have hb : ((n / (k + 1) : ℕ) : ℝ) ≤ complementStart k n ∧
      (complementStart k n : ℝ) ≤ ((n / (k + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast hstart
  have hlo : ((n / (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (k + 1 : ℕ) := Nat.cast_div_le
  have hhi : (n : ℝ) / (k + 1 : ℕ) < ((n / (k + 1) : ℕ) : ℝ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.lt_floor_add_one _
  have hh : 2 * ((n / 2 : ℕ) : ℝ) ≤ n ∧ (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 by omega)
  rw [he]
  simp only [complementValue, hq, ite_false, ← complement_value hk hd]
  rw [Nat.cast_add, Nat.cast_sub (show complementStart k n ≤ n / 2 by omega), Nat.cast_one]
  unfold a
  rw [sub_mul, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
