module

public import Erdos361.UpperBound.Candidate
public import Erdos361.UpperBound.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separation of two subsequences of the candidate coefficient -/

@[expose] public section

namespace Erdos361

/-- When all tested divisors divide the target, every available seed has density
strictly below half the reduced cutoff. The maximum is finite. -/
theorem lowCutoffCandidate_period_lt_half {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 2) :
    lowCutoffCandidate s (constructionPeriod s) < s / 2 := by
  classical
  unfold lowCutoffCandidate
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (constructionCutoff s + 1))
    (show (Finset.range (constructionCutoff s + 1)).Nonempty from
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩)
    (constructionScore s (constructionPeriod s))
  rw [heq]
  by_cases hz : d = 0
  · simp [hz, constructionScore, hs]
  · have hm : d ∈ Finset.Icc 1 (constructionCutoff s) :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, Finset.mem_range_succ_iff.mp hd⟩
    have hdvd : d ∣ constructionPeriod s := Finset.dvd_lcm (f := id) hm
    simpa only [constructionScore, ite_eq_right hz, ite_eq_left hdvd, reciprocalSeedScore] using
      reciprocalSeedScore_lt_half (Nat.pos_of_ne_zero hz) hs hu

/-- The prime-two ramp gives density at least half the reduced cutoff on odd targets. -/
theorem half_le_lowCutoffCandidate_odd {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 2)
    {n : ℕ} (hn : ¬2 ∣ n) : s / 2 ≤ lowCutoffCandidate s n := by
  classical
  have hk : 2 ≤ constructionCutoff s := by
    unfold constructionCutoff
    apply Nat.add_one_le_ceil_iff.mpr
    have hN : 1 ≤ ⌈64 / s⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
    have hN' : (1 : ℝ) ≤ (⌈64 / s⌉₊ : ℝ) := by exact_mod_cast hN
    apply (lt_div_iff₀ hs).mpr
    push_cast
    linarith
  have hr : primeRampScore 2 s = s / 2 := by
    simp [primeRampScore, Finset.sum_range_succ, max_eq_right hs.le,
      max_eq_left (show s - 1 ≤ 0 by linarith)]
  unfold lowCutoffCandidate
  apply Finset.le_sup'_of_le _ (Finset.mem_range_succ_iff.mpr hk)
  simp [constructionScore, hn, Nat.prime_two, hr]

/-- A positive separation occurs on every tail by taking one period multiple
and one odd target. -/
theorem leadingCandidate_separated {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N,
      δ ≤ leadingCandidate c m - leadingCandidate c n := by
  let s := min c (1-c)
  have hs : 0 < s := lt_min hc (by linarith)
  have hhalf : s ≤ 1 / 2 := by
    dsimp [s]
    rcases le_total c (1/2) with h | h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  let Q := constructionPeriod s
  have hQ : 0 < Q := constructionPeriod_pos s
  refine ⟨s/2 - lowCutoffCandidate s Q, sub_pos.mpr (lowCutoffCandidate_period_lt_half hs hhalf), ?_⟩
  intro N
  have hn : N ≤ N * Q := Nat.le_mul_of_pos_right _ hQ
  refine ⟨N * Q, hn, 2 * N + 1, by omega, ?_⟩
  have hdiv : Q ∣ N * Q := dvd_mul_left Q N
  have hg := lowCutoffCandidate_gcd s (N * Q)
  rw [Nat.gcd_eq_right hdiv] at hg
  have hodd : ¬2 ∣ 2 * N + 1 := by omega
  have hhi := half_le_lowCutoffCandidate_odd hs hhalf hodd
  simp only [leadingCandidate, ite_eq_left hu]
  change s/2 - lowCutoffCandidate s Q ≤
    lowCutoffCandidate s (2*N+1) + _ - (lowCutoffCandidate s (N*Q) + _)
  linarith

/-- The leading term implies nonconvergence for every cutoff strictly between zero and one. -/
theorem no_limit_of_generalLeadingTerm (h : GeneralLeadingTerm) {c : ℝ}
    (hc : 0 < c) (hu : c < 1) :
    ¬∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(maximumSizeReal c n : ℝ) / n - L| ≤ ε := by
  rintro ⟨L, hL⟩
  obtain ⟨δ, hδ, hsep⟩ := leadingCandidate_separated hc hu
  obtain ⟨N, hN⟩ := h c hc (δ/5) (by positivity)
  obtain ⟨M, hM⟩ := hL (δ/5) (by positivity)
  obtain ⟨n, hn, m, hm, hdiff⟩ := hsep (max N M)
  have a := (abs_le.mp (hN n ((le_max_left ..).trans hn))).2
  have b := (abs_le.mp (hN m ((le_max_left ..).trans hm))).1
  have u := (abs_le.mp (hM n ((le_max_right ..).trans hn))).1
  have v := (abs_le.mp (hM m ((le_max_right ..).trans hm))).2
  linarith

end Erdos361
