module

public import Erdos361.UpperBound.Outer.Bands.CandidateRamps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # The index-five formula and the candidate

The band-five bound uses the maximum of the base `max (1/42, s - 1/6)`, the weights `s / j` for
a missing `j ≤ 5`, and the weights `(2s - 1/6)/7`, `(2s - 1/10)/11` and `(3s - 1/4)/13` for a
missing prime `7`, `11` or `13`. Each of these is at most the candidate. -/

@[expose] public section

namespace Erdos361

/-- The first three terms give a lower bound for any unit ramp of order at least three. -/
theorem three_terms_le_primeRampScore {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    (s + max 0 (s - 1 / ((d - 1 : ℕ) : ℝ)) + max 0 (s - 2 / ((d - 1 : ℕ) : ℝ))) / d ≤
      primeRampScore d s := by
  let f (j : ℕ) := max 0 (s - (j : ℝ) / (d - 1 : ℕ))
  have hsum : ∑ j ∈ Finset.range 3, f j ≤ ∑ j ∈ Finset.range d, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) fun _ _ _ => le_max_left _ _
  unfold primeRampScore
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  simpa [Finset.sum_range_succ, f, hs] using hsum

variable {s : ℝ} {n : ℕ}

/-- The base of band five is at most the candidate. -/
theorem bandFiveBase_le_lowCutoffCandidate (hs : 1 / 6 ≤ s) (hs' : s ≤ 1 / 5) (n : ℕ) :
    max (1 / 42) (s - 1 / 6) ≤ lowCutoffCandidate s n := by
  have h := bandBase_le_lowCutoffCandidate (k := 5) (by norm_num) (s := s)
    (by norm_num at hs ⊢; exact hs) (by norm_num at hs' ⊢; exact hs')
    (by linarith) n
  unfold bandBase at h
  norm_num at h ⊢
  exact h

/-- The weight of a missing order from two through five is at most the candidate. -/
theorem bandFiveDivisorWeight_le_lowCutoffCandidate (hs : 1 / 6 ≤ s) (hs' : s ≤ 1 / 5)
    (hn : 0 < n) {j : ℕ} (hj : 0 < j) (hjn : ¬ j ∣ n) : s / j ≤ lowCutoffCandidate s n :=
  div_le_lowCutoffCandidate (by linarith) (by linarith) hn hj hjn

/-- The order-seven weight on band five is at most the candidate. -/
theorem bandFiveSevenWeight_le_lowCutoffCandidate (hs : 1 / 6 ≤ s) (hs' : s ≤ 1 / 5)
    (hn : ¬ 7 ∣ n) : (2 * s - 1 / 6) / 7 ≤ lowCutoffCandidate s n := by
  refine le_trans ?_ (primeRampScore_le_lowCutoffCandidate (by linarith) (by linarith)
    (by norm_num) hn)
  refine le_trans ?_ (two_terms_le_primeRampScore (d := 7) (by norm_num) (by linarith))
  norm_num
  linarith [le_max_right (0 : ℝ) (s - 1 / 6)]

/-- The order-eleven weight on band five is at most the candidate. -/
theorem bandFiveElevenWeight_le_lowCutoffCandidate (hs : 1 / 6 ≤ s) (hs' : s ≤ 1 / 5)
    (hn : ¬ 11 ∣ n) : (2 * s - 1 / 10) / 11 ≤ lowCutoffCandidate s n := by
  refine le_trans ?_ (primeRampScore_le_lowCutoffCandidate (by linarith) (by linarith)
    (by norm_num) hn)
  refine le_trans ?_ (two_terms_le_primeRampScore (d := 11) (by norm_num) (by linarith))
  norm_num
  linarith [le_max_right (0 : ℝ) (s - 1 / 10)]

/-- The order-thirteen weight on band five is at most the candidate. -/
theorem bandFiveThirteenWeight_le_lowCutoffCandidate (hs : 1 / 6 ≤ s) (hs' : s ≤ 1 / 5)
    (hn : ¬ 13 ∣ n) : (3 * s - 1 / 4) / 13 ≤ lowCutoffCandidate s n := by
  refine le_trans ?_ (primeRampScore_le_lowCutoffCandidate (by linarith) (by linarith)
    (by norm_num) hn)
  refine le_trans ?_ (three_terms_le_primeRampScore (d := 13) (by norm_num) (by linarith))
  norm_num
  linarith [le_max_right (0 : ℝ) (s - 1 / 12), le_max_right (0 : ℝ) (s - 1 / 6)]

end Erdos361
