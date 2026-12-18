module

public import Erdos361.Reciprocal.LevGrowth
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Accumulated Lev growth with the doubling term retained

The first k increments have a linear lower bound, and later increments
have a common lower bound. Keeping the second sumset explicit makes
it possible to recover its size in the equality case.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Sum Lev's growth bound above two copies, and bound the second increment separately. -/
theorem rigid_lev_growth {B : Finset ℕ} {L k J : ℕ} {x : ℝ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hbounded : B ⊆ Finset.Icc 0 L)
    (hgcd : B.gcd id = 1) (hcard : 3 ≤ B.card) (hk : 2 ≤ k) (hJ : k ≤ J)
    (hx : x ≤ (B.card : ℝ) - 2) (hxL : ((k : ℝ) + 1) * x ≤ L) :
    2 * ((B + B).card : ℝ) + ((2 * (J : ℝ) - k) * (k + 1) - 6) * x ≤
      2 * ((repeatedSumset B J).card : ℝ) ∧
    (B.card : ℝ) + 2 * x ≤ (B + B).card := by
  have step (i j : ℕ) (hi : i ≤ k + 1) (hj : i ≤ j + 1) :
      ((repeatedSumset B j).card : ℝ) + i * x ≤ (repeatedSumset B (j + 1)).card := by
    have h := (Nat.cast_le (α := ℝ)).mpr
      (lev_growth hzero htop hbounded hgcd hcard j)
    rw [Nat.cast_add, Nat.cast_min] at h
    refine le_trans (add_le_add_right (le_min ?_ ?_) _) h
    · rcases le_total x 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (by positivity)
      · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hpos).trans hxL
    · have hmul := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_right (B.card - 2) hj)
      rw [Nat.cast_add]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      apply le_trans _ hmul
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ B.card), Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
  have htwo : repeatedSumset B 2 = B + B := two_nsmul B
  have early (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
      2 * ((B + B).card : ℝ) + ((j : ℝ) * (j + 1) - 6) * x ≤
        2 * ((repeatedSumset B j).card : ℝ) := by
    induction j, hj using Nat.le_induction with
    | base => rw [htwo]; norm_num
    | succ j _ ih =>
      have hs := step (j + 1) j (by omega) le_rfl
      push_cast at hs ⊢
      linarith only [hs, ih (by omega)]
  refine ⟨?_, ?_⟩
  · induction J, hJ using Nat.le_induction with
    | base => linarith only [early k hk le_rfl]
    | succ j hj ih =>
      have hs := step (k + 1) j le_rfl (by omega)
      push_cast at hs ⊢
      linarith only [hs, ih]
  · have hs := step 2 1 (by omega) le_rfl
    simpa only [htwo, show repeatedSumset B 1 = B from one_nsmul B, Nat.cast_ofNat] using hs

end Erdos361.Reciprocal
