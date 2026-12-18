module

public import Erdos361.Exact.RigidZeroAverage
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing minimum at a reciprocal endpoint

The limiting mass exceeds the paired-window bound with a fixed saving.
The error from the uppermost periods disappears at scale zero.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The endpoint is eventually much larger than the least positive member,
and the count exceeds the upper bound in the absence of two residue classes. -/
theorem zero_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hP : StandingProfile U S P 0)
    (hm : 1 / ((k : ℝ) * (k + 1)) ≤ P (1 / (k : ℝ))) :
    ∀ᶠ n in (U : Filter ℕ),
      let N := n / k
      let x := leastPositive (S n)
      x * 500 ≤ N ∧
        (1 / ((k : ℝ) + 1) - (1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 1))) / 100) * N +
          100 * x < (semigroupPrefixCard (S n) N : ℝ) := by
  let c := 1 / (k : ℝ)
  let γ := 1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 1))
  let b := 1 / ((k : ℝ) + 1) - γ / 100
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have hg : 0 < γ := by dsimp [γ]; positivity
  have hN : Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / n) U (𝓝 c) := by
    apply Shared.tendsto_div_of_abs_sub_le hP.le_atTop (K := 2)
    refine Eventually.of_forall fun n => ?_
    have hfloor : ⌊c * n⌋₊ = n / k := by
      rw [show c * n = (n : ℝ) / k by dsimp [c]; ring, Nat.floor_div_eq_div]
    simpa only [hfloor] using Shared.abs_floor_sub_le hc.le n
  have hmass := Shared.profileAlongCutoffs U S P hP.toIsProfile (fun n => n / k) c hN
  have hstrict : b * c + 100 * 0 < P c := by
    have heq : 1 / ((k : ℝ) + 1) * c = 1 / ((k : ℝ) * (k + 1)) := by
      dsimp [c]
      rw [← one_div_mul_one_div, mul_comm]
    refine lt_of_lt_of_le ?_ hm
    rw [← heq]
    dsimp only [b]
    linarith [mul_pos hg hc]
  have hsize := (hP.scale.mul_const 500).eventually_lt hN (by simpa using hc)
  have hcost := ((hN.const_mul b).add (hP.scale.const_mul 100)).eventually_lt hmass hstrict
  filter_upwards [hsize, hcost, hP.le_atTop (eventually_gt_atTop 0)] with n hs hm' hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn'] at hs
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hm'
  exact ⟨by exact_mod_cast hs.le, hm'⟩

end Erdos361.Reciprocal
