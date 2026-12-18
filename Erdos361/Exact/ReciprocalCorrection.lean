module

public import Erdos361.Exact.ReciprocalExact
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded corrections at reciprocal cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem quotient_bounds (m d : ℕ) :
    ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / d ∧ (m : ℝ) / d < ((m / d : ℕ) : ℝ) + 1 := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

/-- The slope is 1 / (k q), where q is the least nondivisor
capped at k + 1. This includes the endpoint k = 1. -/
theorem reciprocal_approx (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset ℝ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ a ∈ S,
      |(maximumSizeReal (1 / (k : ℝ)) n : ℝ) - a * n| ≤ C := by
  let slope := fun q : ℕ => 1 / ((k * q : ℕ) : ℝ)
  refine ⟨(Finset.Icc 2 (k + 1)).image slope, 2 * k, ?_⟩
  filter_upwards [maximumSizeReal_reciprocal_exact k hk] with n he
  rw [he, davisValue]
  have hmem (q : ℕ) (hl : 2 ≤ q) (hu : q ≤ k + 1) :
      slope q ∈ (Finset.Icc 2 (k + 1)).image slope :=
    Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hl, hu⟩, rfl⟩
  have hslope (q : ℕ) : slope q * n = (n : ℝ) / ((k * q : ℕ) : ℝ) := by
    unfold slope
    rw [div_mul_eq_mul_div, one_mul]
  split
  · rename_i hk1
    refine ⟨slope 2, hmem 2 le_rfl (by omega), ?_⟩
    rw [hslope, hk1, one_mul]
    obtain ⟨hl, hu⟩ := quotient_bounds n 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hk2 : 2 ≤ k := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  split
  · rename_i hq
    let q := leastNondivisor n
    have hq2 : 2 ≤ q := two_le_leastNondivisor n
    refine ⟨slope q, hmem q hq2 (by omega), ?_⟩
    rw [hslope, Nat.div_div_eq_div_mul, Nat.cast_sub (hq2.trans (Nat.le_add_left _ _)),
      Nat.cast_add, Nat.cast_ofNat]
    obtain ⟨hl, hu⟩ := quotient_bounds n (k * q)
    have hq' : (2 : ℝ) ≤ q ∧ (q : ℝ) ≤ k := by exact_mod_cast And.intro hq2 hq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨slope (k + 1), hmem _ (by omega) le_rfl, ?_⟩
    have hs : slope (k + 1) * n = (n : ℝ) / k - (n : ℝ) / (k + 1 : ℕ) := by
      rw [hslope, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    have hfloor : intervalFloor k n ≤ n / (k + 1) := Nat.div_le_div_right (Nat.sub_le _ _)
    have hle := hfloor.trans (Nat.div_le_div_left (Nat.le_succ k) hk)
    rw [hs, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hle, Nat.cast_ofNat]
    have hl : (intervalFloor k n : ℝ) ≤ (n : ℝ) / (k + 1 : ℕ) :=
      (Nat.cast_le.mpr hfloor).trans (quotient_bounds n (k + 1)).1
    have hu : (n : ℝ) / (k + 1 : ℕ) < intervalFloor k n + 1 + (k : ℝ) := by
      rw [div_lt_iff₀ (by positivity), add_mul, mul_comm (_ + 1 : ℝ)]
      have h : n - k * (k + 1) / 2 < (k + 1) * (intervalFloor k n + 1) :=
        Nat.lt_mul_div_succ _ (Nat.succ_pos k)
      exact_mod_cast (show n < (k + 1) * (intervalFloor k n + 1) + k * (k + 1) by omega)
    obtain ⟨hl', hu'⟩ := quotient_bounds n k
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
