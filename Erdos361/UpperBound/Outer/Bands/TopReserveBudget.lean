module

public import Erdos361.UpperBound.Outer.Bands.TopReserveWords
public import Erdos361.UpperBound.Outer.Bands.ReserveArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the two accessible physical reserve costs -/

@[expose] public section

namespace Erdos361

/-- The two short-word obstructions at the same reserve force the total physical deficit
above the join budget. All deficits here are measured in integer units of the target. -/
theorem topReserve_budget_le_deficit {n k j d R U V H : ℕ} (hd : 2 ≤ d) (hj : 2 ≤ j)
    (hreserve : j * R ≤ H) (hrest : U + (j - 2) * V ≤ H)
    (hfirst : n ≤ (d - 1) * U + 2 * R) (hsecond : n ≤ d / 2 * V + 2 * R)
    (hcheck : topHoleBudget k j d * (1 + 2 * topReserveRate j d / j) ≤ topReserveRate j d) :
    (n : ℝ) * topHoleBudget k j d ≤ H := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have heR : (0 : ℝ) < (d / 2 : ℕ) := by exact_mod_cast (show 0 < d / 2 by omega)
  have hR : (j : ℝ) * R ≤ H := by exact_mod_cast hreserve
  have hUV : (U : ℝ) + ((j : ℝ) - 2) * V ≤ H := by
    have h : (U : ℝ) + ((j - 2 : ℕ) : ℝ) * V ≤ H := by exact_mod_cast hrest
    simpa only [Nat.cast_sub hj, Nat.cast_ofNat] using h
  have h₁ : (n : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * U + 2 * R := by exact_mod_cast hfirst
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h₁
  have h₂ : (n : ℝ) ≤ ((d / 2 : ℕ) : ℝ) * V + 2 * R := by exact_mod_cast hsecond
  let c := topReserveRate j d
  have hc : 0 ≤ c := add_nonneg (by exact div_nonneg (by norm_num) (by linarith : 0 ≤ (d : ℝ) - 1))
    (div_nonneg (by linarith) heR.le)
  have hu : ((n : ℝ) - 2 * R) / (d - 1) ≤ U :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hv : ((n : ℝ) - 2 * R) / (d / 2 : ℕ) ≤ V :=
    (div_le_iff₀ heR).mpr (by linarith)
  have hsum : ((n : ℝ) - 2 * R) * c ≤ H := calc
    _ = ((n : ℝ) - 2 * R) / (d - 1) + ((j : ℝ) - 2) * (((n : ℝ) - 2 * R) / (d / 2 : ℕ)) := by
      unfold c topReserveRate
      ring
    _ ≤ (U : ℝ) + ((j : ℝ) - 2) * V := add_le_add hu (mul_le_mul_of_nonneg_left hv (by linarith))
    _ ≤ H := hUV
  have hR' : (R : ℝ) ≤ H / j := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hfactor : 0 < 1 + 2 * c / (j : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hfactor
  calc (n : ℝ) * topHoleBudget k j d * (1 + 2 * c / j) ≤ n * c := by
         rw [mul_assoc]
         exact mul_le_mul_of_nonneg_left hcheck (Nat.cast_nonneg _)
       _ ≤ (H : ℝ) + 2 * (H / j) * c := by
         nlinarith [mul_le_mul_of_nonneg_right hR' hc]
       _ = (H : ℝ) * (1 + 2 * c / j) := by ring

end Erdos361
