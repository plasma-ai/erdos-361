module

public import Erdos361.UpperBound.GoodCoreTransfer
public import Erdos361.UpperBound.LowerBound
public import Erdos361.UpperBound.UpperReduction
import Mathlib.Tactic.Linarith

/-! # Reduction of the full candidate asymptotic to its reduced upper bound -/

@[expose] public section

namespace Erdos361

/-- At a reduced cutoff, extension adds no constant. -/
theorem leadingCandidate_eq_low {s : ℝ} (hs : s ≤ 1 / 2) (n : ℕ) :
    leadingCandidate s n = lowCutoffCandidate s n := by
  have hsmall : s < 1 := by linarith
  have hmin : min s (1 - s) = s := min_eq_left (by linarith)
  have hshift : max 0 (s - 1 / 2) = 0 := max_eq_left (by linarith)
  simp only [leadingCandidate, ite_eq_left hsmall, hmin, hshift, add_zero]

/-- The normalized maximum is eventually above the explicit coefficient less any fixed error. -/
theorem allCutoffCandidate_asymptotic_lower {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, leadingCandidate c n - ε ≤ (maximumSizeReal c n : ℝ) / n := by
  by_cases hlow : c ≤ 1 / 2
  · simpa only [leadingCandidate_eq_low hlow] using lowCutoffCandidate_asymptotic_lower hc.le hε
  by_cases hlarge : 1 ≤ c
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn' : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    have hcost := (div_lt_iff₀ hε).mp (hN.trans_le hNn)
    apply (le_div_iff₀ hnR).mpr
    nlinarith [(abs_le.mp (largeCutoffCandidate_bound hlarge hn')).1]
  have hclt : c < 1 := lt_of_not_ge hlarge
  have he : 0 < ε / 2 := by linarith
  obtain ⟨N, hN, href⟩ := distinct_reflection_eventually (ε / 2) he
  obtain ⟨M, hM⟩ := lowCutoffCandidate_asymptotic_lower (s := 1 - c) (by linarith) he
  refine ⟨max N M, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left ..).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hnN
  have hsub := (le_div_iff₀ hnR).mp (hM n ((le_max_right ..).trans hn))
  have htransfer := (abs_le.mp (href n hnN c (by linarith) hclt)).1
  have hmin : min c (1 - c) = 1 - c := min_eq_right (by linarith)
  have hshift : max 0 (c - 1 / 2) = c - 1 / 2 := max_eq_right (by linarith)
  simp only [leadingCandidate, ite_eq_left hclt, hmin, hshift]
  apply (le_div_iff₀ hnR).mpr
  nlinarith

/-- The explicit leading term is equivalent to the upper bound through one half. -/
theorem generalLeadingTerm_iff_lowCutoffUpper : GeneralLeadingTerm ↔ LowCutoffUpper := by
  constructor
  · intro h s hs hhalf ε hε
    obtain ⟨N, hN⟩ := h s hs ε hε
    refine ⟨N + 1, fun n hn => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hbound := (abs_le.mp (hN n (by omega))).2
    rw [leadingCandidate_eq_low hhalf] at hbound
    have hupper : (maximumSizeReal s n : ℝ) / n ≤ lowCutoffCandidate s n + ε := by linarith
    simpa only [mul_comm] using (div_le_iff₀ hnR).mp hupper
  · intro h c hc ε hε
    obtain ⟨N, hN⟩ := allCutoffUpper_of_low h hc hε
    obtain ⟨M, hM⟩ := allCutoffCandidate_asymptotic_lower hc hε
    refine ⟨max N M + 1, fun n hn => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hupper : (maximumSizeReal c n : ℝ) / n ≤ leadingCandidate c n + ε := by
      apply (div_le_iff₀ hnR).mpr
      simpa only [mul_comm] using hN n (by omega)
    have hlower := hM n (by omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361
