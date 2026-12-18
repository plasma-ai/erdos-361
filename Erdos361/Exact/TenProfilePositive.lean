module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Positive minimum at the three-band cutoff

The double of the dense terminal interval contains every target with
limiting ratio 599/1000. A vanishing minimum would have a multiple
of limiting ratio 401/1000, giving the missing sum.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The final interval forces a positive limiting minimum. -/
theorem ten_profile_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (htail : P (3 / 10) - P (921 / 3080) = 3 / 10 - 921 / 3080) : 0 < a := by
  by_contra! ha
  have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun n =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n)
  let x (n : ℕ) := leastPositive (S n)
  let z (n : ℕ) := (401 * n / 1000 / x n + 1) * x n
  have hz : ∀ᶠ n in U, z n ∈ S n := by
    filter_upwards [hS] with n hn
    simpa only [smul_eq_mul] using
      (S n).nsmul_mem (leastPositive_mem_of_pos hn.2) (401 * n / 1000 / x n + 1)
  have hlim : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 (401 / 1000)) := by
    have hupper := hP.scale.const_add (401 / 1000)
    rw [le_antisymm ha ha0, add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hS, hP.le_atTop (eventually_gt_atTop 0)] with n hn hnpos
      have hlt : 401 * n / 1000 < z n :=
        (Nat.div_lt_iff_lt_mul hn.2).mp (Nat.lt_succ_self _)
      have h : 401 * (n : ℝ) ≤ 1000 * z n := by
        exact_mod_cast (show 401 * n ≤ 1000 * z n by omega)
      rw [le_div_iff₀ (Nat.cast_pos.mpr hnpos)]
      linarith
    · filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hle : z n ≤ 401 * n / 1000 + x n := by
        unfold z
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      have h : 1000 * (z n : ℝ) ≤ 401 * n + 1000 * x n := by
        exact_mod_cast (show 1000 * z n ≤ 401 * n + 1000 * x n by omega)
      change (z n : ℝ) / n ≤ 401 / 1000 + (x n : ℝ) / n
      rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      linarith
  have hfloor (w : ℝ) (hw : 0 ≤ w) :
      Tendsto (fun n : ℕ => (⌊w * n⌋₊ : ℝ) / n) U (𝓝 w) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hw))
  have hgap := (Shared.shellGap U S P a _ _ _ _ hP
    (hfloor (921 / 3080) (by norm_num)) (hfloor (3 / 10) (by norm_num)) (by norm_num)).2
  exact hgap z (401 / 1000) hz hlim ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
