module

public import Erdos361.UpperBound.FullStatementBridge
import Erdos361.UpperBound.LargeCutoff
import Erdos361.UpperBound.LowerBound
import Erdos361.Exact.OuterWitness
import Mathlib.Tactic.Linarith

/-!
# A bounded loss below the leading term

Above one half the band and prime-ramp scores reflect exactly. For
multiples, complete the complementary pairs after the reflected prefix.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Rounding the midpoint and the multiple count costs at most two sites. -/
private theorem reflected_multiples_lower {c : ℝ} (hc : 1 / 2 ≤ c) (hu : c < 1)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdiv : ¬ d ∣ n) :
    ((1 - c) / d + (c - 1 / 2)) * n ≤ (maximumSizeReal c n : ℝ) + 2 := by
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : M < n := (Nat.floor_lt' hn.ne').mpr
    (by simpa using mul_lt_mul_of_pos_right hu hn')
  have hlo : (M : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hhi : c * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (N : ℝ) + M + 1 = n := by
    exact_mod_cast (show N + M + 1 = n by unfold N; omega)
  have hN : 2 * N < n := by
    exact_mod_cast (show 2 * (N : ℝ) < n by nlinarith)
  have hcount := outer_witness hdiv hN
  rw [show n - N - 1 = M by unfold N; omega] at hcount
  have hbound : (↑(n / 2) : ℝ) - N + ↑(N / d) ≤ maximumSizeReal c n := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcount
    rwa [Nat.cast_add, Nat.cast_sub (by omega : N ≤ n / 2)] at h
  have hhalf : (n : ℝ) ≤ 2 * (↑(n / 2) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hmult : (1 - c) / d * n ≤ (↑(N / d) : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
    refine le_trans (b := (N : ℝ) + 1) (by linarith) ?_
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N / d))
  linarith

/-- Each reflected candidate loses at most twice its index plus two. -/
private theorem reflected_score_lower {c : ℝ} (hc : 1 / 2 ≤ c) (hu : c < 1)
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (constructionScore (1 - c) n d + (c - 1 / 2)) * n ≤
      (maximumSizeReal c n : ℝ) + 2 * d + 2 := by
  classical
  have hc' : 0 ≤ c := by linarith
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · have h := reciprocalSeed_lower (k := 1) one_pos hn hc'
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
      min_eq_left hu.le, Nat.cast_add, max_eq_right (by linarith : 0 ≤ c - 1 / (1 + 1))] at h
    simp only [constructionScore, ite_true, Nat.cast_zero, zero_add]
    linarith
  have hseed : (reciprocalSeedScore d (1 - c) + (c - 1 / 2)) * n ≤
      (maximumSizeReal c n : ℝ) + 2 * d + 2 := by
    unfold reciprocalSeedScore
    rw [reciprocalSeedScore_reflection hd hc' hu.le]
    linarith [reciprocalSeed_lower hd hn hc']
  have hmax {v : ℝ} (hv : (v + (c - 1 / 2)) * n ≤ (maximumSizeReal c n : ℝ) + 2 * d + 2) :
      (max (reciprocalSeedScore d (1 - c)) v + (c - 1 / 2)) * n ≤
        (maximumSizeReal c n : ℝ) + 2 * d + 2 := by
    rcases max_choice (reciprocalSeedScore d (1 - c)) v with h | h <;> rwa [h]
  unfold constructionScore
  rw [ite_eq_right hd.ne']
  split_ifs with hdiv hp hpow
  · exact hseed
  · apply hmax
    rw [primeRampScore_reflect hp.two_le]
    have h : primeRampScore d c * n ≤ maximumSizeReal c n + (d : ℝ) + 1 :=
      primeRamp_lower c hp hdiv
    linarith
  · apply hmax
    linarith [reflected_multiples_lower hc hu hn hd hdiv]
  · exact hseed

/-- The construction loss is bounded independently of the target. -/
theorem leading_lower_bounded {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, leadingCoefficient c n * n - C ≤ (maximumSizeReal c n : ℝ) := by
  classical
  refine ⟨2 * constructionCutoff (min c (1 - c)) + 2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [leadingCoefficient_eq_leadingCandidate hc]
  by_cases hu : c < 1
  · rw [leadingCandidate, ite_eq_left hu]
    rcases le_total c (1 / 2) with hl | hh
    · rw [min_eq_left (by linarith : c ≤ 1 - c), max_eq_left (by linarith)]
      linarith [lowCutoffCandidate_lower hc.le n]
    rw [min_eq_right (by linarith : 1 - c ≤ c), max_eq_right (by linarith)]
    let K := constructionCutoff (1 - c)
    have hne : (Finset.range (K + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup' hne (constructionScore (1 - c) n)
    have hdK : (d : ℝ) ≤ constructionCutoff (1 - c) := by
      exact_mod_cast Finset.mem_range_succ_iff.mp hd
    rw [lowCutoffCandidate, he]
    linarith [reflected_score_lower hh hu hn d]
  · have h := (abs_le.mp (largeCutoffCandidate_bound (le_of_not_gt hu) hn)).1
    linarith [Nat.cast_nonneg (α := ℝ) (constructionCutoff (min c (1 - c)))]

end Erdos361.Reciprocal
