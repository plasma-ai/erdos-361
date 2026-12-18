module

public import Erdos361.UpperBound.GeneralReduction
public import Erdos361.UpperBound.SeedTail
import Mathlib.Tactic.Linarith

/-! # Rational cutoff reduction for the explicit upper bound -/

@[expose] public section

namespace Erdos361

/-- Enlarging the cutoff increases each of the available construction scores. -/
theorem constructionScore_mono (n d : ℕ) : Monotone (fun s => constructionScore s n d) := by
  intro s t hst
  have hseed : reciprocalSeedScore d s ≤ reciprocalSeedScore d t := by
    apply Finset.sum_le_sum
    intro j _
    exact max_le_max_left _ (sub_le_sub_right (min_le_min_right _ hst) _)
  have hramp : primeRampScore d s ≤ primeRampScore d t := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    apply Finset.sum_le_sum
    intro j _
    exact max_le_max_left _ (sub_le_sub_right hst _)
  classical
  simp only [constructionScore]
  split_ifs <;> first | rfl | exact hseed | exact max_le_max hseed hramp |
    exact max_le_max hseed (div_le_div_of_nonneg_right hst (Nat.cast_nonneg d))

/-- Monotonicity holds even when the explicit cutoff on construction indices decreases. -/
theorem lowCutoffCandidate_mono {s t : ℝ} (hs : 0 < s) (ht : t ≤ 1 / 2) (hst : s ≤ t)
    (n : ℕ) : lowCutoffCandidate s n ≤ lowCutoffCandidate t n := by
  obtain ⟨d, hd⟩ := (lowCutoffCandidate_isGreatest hs (hst.trans ht) n).1
  rw [← hd]
  exact (constructionScore_mono n d hst).trans
    (constructionScore_le_lowCutoffCandidate (hs.trans_le hst) ht n d)

/-- The reduced upper-bound inequality restricted to rational cutoffs. -/
def RationalCutoffUpper : Prop :=
  ∀ q : ℚ, 0 < q → q ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    (maximumSizeReal q n : ℝ) ≤ n * (lowCutoffCandidate q n + ε)

/-- Approximating the cutoff from below extends the rational upper bound to all reduced cutoffs. -/
theorem lowCutoffUpper_iff_rationalCutoffUpper : LowCutoffUpper ↔ RationalCutoffUpper := by
  have hhalfcast : (((1 / 2 : ℚ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
  constructor
  · intro h q hq hhalf
    exact h q (by exact_mod_cast hq) (hhalfcast ▸ Rat.cast_le.mpr hhalf)
  · intro h s hs hhalf ε hε
    obtain ⟨q, hqs, hs'⟩ := exists_rat_btwn (max_lt hs (show s - ε / 3 < s by linarith))
    have hqpos : (0 : ℝ) < q := (le_max_left ..).trans_lt hqs
    have hqnear : s - ε / 3 < (q : ℝ) := (le_max_right ..).trans_lt hqs
    have hqhalf : (q : ℝ) ≤ 1 / 2 := hs'.le.trans hhalf
    obtain ⟨N, hN⟩ := h q (by exact_mod_cast hqpos) (Rat.cast_le.mp (hhalfcast.symm ▸ hqhalf)) (ε / 3) (by linarith)
    obtain ⟨B, hB⟩ := exists_nat_gt (3 / ε)
    refine ⟨max N B, fun n hn => ?_⟩
    have hBn : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n from (le_max_right ..).trans hn)
    have hcost := (div_lt_iff₀ hε).mp (hB.trans_le hBn)
    have hmono := mul_le_mul_of_nonneg_left (lowCutoffCandidate_mono hqpos hhalf hs'.le n)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hchange := (abs_le.mp (abs_maximumSizeReal_sub_le hs.le hqpos.le n)).2
    rw [abs_of_nonneg (sub_nonneg.mpr hs'.le)] at hchange
    have hclose := mul_le_mul_of_nonneg_right (show s - (q : ℝ) ≤ ε / 3 by linarith)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith [hN n ((le_max_left ..).trans hn)]

/-- The reduced rational upper bounds imply the formula for every positive real cutoff. -/
theorem generalLeadingTerm_iff_rationalCutoffUpper : GeneralLeadingTerm ↔ RationalCutoffUpper :=
  generalLeadingTerm_iff_lowCutoffUpper.trans lowCutoffUpper_iff_rationalCutoffUpper

end Erdos361
