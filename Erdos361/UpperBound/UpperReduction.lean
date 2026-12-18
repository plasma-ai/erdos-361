module

public import Erdos361.UpperBound.LargeCutoff
public import Erdos361.UpperBound.SeedReflectionUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reduction of all upper bounds to the reduced cutoff -/

@[expose] public section

namespace Erdos361

/-- The uniform upper bound for each fixed positive cutoff through one half. -/
def LowCutoffUpper : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (maximumSizeReal s n : ℝ) ≤ n * (lowCutoffCandidate s n + ε)

/-- The reduced upper bound implies the upper bound at reflected cutoffs. -/
theorem allCutoffUpper_of_low (hupper : LowCutoffUpper) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (maximumSizeReal c n : ℝ) ≤ n * (leadingCandidate c n + ε) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (4 / ε)
  have hcost {n : ℕ} (hn : B + 1 ≤ n) : 4 ≤ (n : ℝ) * ε := by
    have hBn : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
    exact ((div_lt_iff₀ hε).mp (hB.trans_le hBn)).le
  by_cases hlarge : 1 ≤ c
  · refine ⟨B + 1, fun n hn => ?_⟩
    have h := (abs_le.mp (largeCutoffCandidate_bound hlarge (show 0 < n by omega))).2
    linarith [hcost hn, mul_add (n : ℝ) (leadingCandidate c n) ε]
  have hclt : c < 1 := lt_of_not_ge hlarge
  by_cases hlow : c ≤ 1 / 2
  · obtain ⟨N, hN⟩ := hupper c hc hlow ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hmin : min c (1 - c) = c := min_eq_left (by linarith)
    have hzero : max 0 (c - 1 / 2) = 0 := max_eq_left (by linarith)
    simpa only [leadingCandidate, ite_eq_left hclt, hmin, hzero, add_zero] using hN n hn
  · obtain ⟨N, hN⟩ := hupper (1 - c) (by linarith) (by linarith) (ε / 2) (by linarith)
    refine ⟨max N (B + 1), fun n hn => ?_⟩
    have hsub := hN n ((le_max_left ..).trans hn)
    have href := seedReflection_upper c n (by linarith) hclt.le
    have hmin : min c (1 - c) = 1 - c := min_eq_right (by linarith)
    have hshift : max 0 (c - 1 / 2) = c - 1 / 2 := max_eq_right (by linarith)
    simp only [leadingCandidate, ite_eq_left hclt, hmin, hshift]
    nlinarith [hcost ((le_max_right ..).trans hn)]

end Erdos361
