module

public import Erdos361.UpperBound.Candidate
public import Erdos361.UpperBound.Seed
public import Erdos361.UpperBound.PrimeRamp
public import Erdos361.UpperBound.Multiples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The complete finite lower construction at a reduced cutoff -/

@[expose] public section

namespace Erdos361

/-- Any single candidate construction incurs at most twice its index in rounding loss. -/
theorem constructionScore_lower {s : ℝ} (hs : 0 ≤ s) (n d : ℕ) :
    n * constructionScore s n d ≤ (maximumSizeReal s n : ℝ) + 2 * d := by
  classical
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · simp [constructionScore]
  have hseed : n * reciprocalSeedScore d s ≤ (maximumSizeReal s n : ℝ) + 2 * d := by
    exact sub_le_iff_le_add.mp (reciprocalSeed_lower hd hn hs)
  have hpos : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmax {v : ℝ} (hv : n * v ≤ (maximumSizeReal s n : ℝ) + 2 * d) :
      n * max (reciprocalSeedScore d s) v ≤ (maximumSizeReal s n : ℝ) + 2 * d := by
    rcases le_total (reciprocalSeedScore d s) v with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  by_cases hdiv : d ∣ n
  · simpa [constructionScore, hd.ne', hdiv] using hseed
  by_cases hprime : d.Prime
  · simp only [constructionScore, ite_eq_right hd.ne', ite_eq_right hdiv, ite_eq_left hprime]
    apply hmax
    have hr : primeRampScore d s * n ≤ (maximumSizeReal s n : ℝ) + d + 1 :=
      primeRamp_lower s hprime hdiv
    linarith [mul_comm (n : ℝ) (primeRampScore d s)]
  by_cases hpow : ∃ p a : ℕ, p.Prime ∧ 2 ≤ a ∧ d = p ^ a
  · simp only [constructionScore, ite_eq_right hd.ne', ite_eq_right hdiv, ite_eq_right hprime,
      ite_eq_left hpow]
    apply hmax
    linarith [multiples_lower hd hdiv s]
  · simpa only [constructionScore, ite_eq_right hd.ne', ite_eq_right hdiv, ite_eq_right hprime,
      ite_eq_right hpow] using hseed

/-- The error is independent of the target integer, including at irrational cutoffs. -/
theorem lowCutoffCandidate_lower {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    n * lowCutoffCandidate s n ≤ (maximumSizeReal s n : ℝ) + 2 * constructionCutoff s := by
  classical
  let indices := Finset.range (constructionCutoff s + 1)
  have hne : indices.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨d, hd, hscore⟩ := Finset.exists_mem_eq_sup' hne (constructionScore s n)
  have hdK : (d : ℝ) ≤ constructionCutoff s := by exact_mod_cast Finset.mem_range_succ_iff.mp hd
  change (n : ℝ) * indices.sup' hne (constructionScore s n) ≤ _
  rw [hscore]
  linarith [constructionScore_lower hs n d]

/-- The normalized maximum is eventually above the full candidate less any positive error. -/
theorem lowCutoffCandidate_asymptotic_lower {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, lowCutoffCandidate s n - ε ≤ (maximumSizeReal s n : ℝ) / n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (constructionCutoff s : ℝ) / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlarge : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hbound := (div_lt_iff₀ hε).mp (hN.trans_le hlarge)
  apply (le_div_iff₀ hpos).mpr
  linarith [lowCutoffCandidate_lower hs n, mul_comm (n : ℝ) (lowCutoffCandidate s n),
    mul_comm (n : ℝ) ε]

end Erdos361
