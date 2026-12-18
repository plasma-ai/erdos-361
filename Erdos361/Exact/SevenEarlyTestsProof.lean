module

public import Erdos361.Exact.SevenEarlyData
public import Erdos361.Exact.SevenEarlyTests
import Erdos361.Exact.SevenEarlyMod
import Erdos361.Exact.SevenEarlyTestsTail
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Short-prefix comparisons for the interleaved windows below eight twenty-sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s y z : ℝ}

/-- For a dense prefix the translated sixteenfold interval already straddles one. -/
private theorem seven_early_sixteen (D : SevenEarlyData U S P a s)
    (hy : 0 ≤ y) (hp : z ≤ P y) (hz : 0 < z) (h2 : y - a < 2 * z)
    (hl : 14 * a + 2 * y - 2 * z < 1) (hu : 1 < 16 * (a + z)) : False := by
  obtain ⟨b, d, k, hd, hk, hb, hpack, -, hlev⟩ := T5b.donorLev D.hP D.hd hy (hz.trans_le hp)
  have hdk : k * d < 2 := by
    by_contra! h
    have hc : (2 : ℝ) ≤ (k : ℝ) * d := by exact_mod_cast h
    linarith only [hp, h2, hb, hpack, mul_le_mul_of_nonneg_right hc (hz.le.trans hp)]
  have hd1 : d = 1 := by have := Nat.le_mul_of_pos_left d hk; omega
  subst d
  have hk1 : k = 1 := by omega
  subst k
  have hh := hlev 16 (by decide) (by decide) (Or.inr (by decide))
  norm_num [levL, levU] at hpack hh
  rcases hh with hh | hh <;> linarith

/-- The growth comparisons force a gcd of at least seven. When the
packing bound leaves seven or eight, the conductor excludes both. -/
private theorem seven_early_growth (D : SevenEarlyData U S P a s)
    (hy : 0 ≤ y) (hp : z ≤ P y) (h25 : y ≤ 25 * z) (hz : 0 < z)
    (hg : ∀ h : ℕ, 1 ≤ h → h ≤ 25 → h * y - h * (h + 1 : ℝ) * z / 2 < 1 / 2)
    (hcase : y - a < 7 * z ∨
      (y - a < 9 * z ∧ 2 * (y - 7 * z) < 1 - 3 * s ∧ 3 * y < 28 * z)) : False := by
  have hP := hz.trans_le hp
  obtain ⟨d, j, hd, hj, hpack, hspace, htail⟩ := seven_early_tests_tail D.hP hy hP
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj25 : j ≤ 25 := by
    have hdp : z ≤ (d : ℝ) * P y := hp.trans (le_mul_of_one_le_left hP.le hd1)
    have h : (j : ℝ) ≤ 25 := by
      apply le_of_mul_le_mul_right _ hz
      linarith only [hpack, h25, mul_le_mul_of_nonneg_left hdp (Nat.cast_nonneg j)]
    exact_mod_cast h
  have hd7 : 7 ≤ d := by
    by_contra! h
    have hdiv : d ∣ 60 := by interval_cases d <;> decide
    have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 :=
      D.hd.mono fun n hn => (ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hn)
    have htarget := one_le_of_labelTail_target D.hP hb htail
    have hdp : z ≤ (d : ℝ) * P y := hp.trans (le_mul_of_one_le_left hP.le hd1)
    have hmul := mul_le_mul_of_nonneg_left hdp
      (show (0 : ℝ) ≤ j * (j + 1 : ℝ) by positivity)
    linarith only [htarget, hg j hj hj25, hmul]
  have hd7' : (7 : ℝ) ≤ d := by exact_mod_cast hd7
  have hdp : 7 * z ≤ (d : ℝ) * P y := mul_le_mul hd7' hp hz.le (by positivity)
  rcases hcase with h7 | ⟨h9, hgap, hshort⟩
  · exact h7.not_ge (hdp.trans hspace)
  have hd89 : d = 7 ∨ d = 8 := by
    have : d < 9 := by
      by_contra! h
      have hc : (9 : ℝ) ≤ d := by exact_mod_cast h
      exact h9.not_ge ((mul_le_mul hc hp hz.le (by positivity)).trans hspace)
    omega
  have hj1 : j = 1 := by
    by_contra! h
    have hc : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have hmul := mul_le_mul hc hdp (by positivity) (Nat.cast_nonneg j)
    linarith only [hmul, hpack, hshort, hz]
  subst j
  norm_num at htail hpack
  exact seven_early_mod D hd89 (by linarith only [hpack]) (by linarith only [hgap, hdp]) htail

/-- Any of the four tests permits payment for the retained prefix strictly below `z`. -/
theorem seven_early_tests (D : SevenEarlyData U S P a s) (hy : 0 ≤ y)
    (h : SevenEarlyTests s a y z) : P y < z := by
  by_contra! hp
  rcases h with ⟨hz, h1⟩ | ⟨hy', h7⟩ | ⟨hz, h2, hl, hu⟩ | ⟨h25, hz, hg, hcase⟩
  · have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
    rcases le_total y a with hya | hay
    · linarith only [profile_monotone D.hP.toIsProfile hya, hzero, hp, hz]
    · linarith only [profile_sub_le D.hP.toIsProfile hay, hzero, hp, h1]
  · refine seven_early_growth D hy hp (by linarith) (by linarith) ?_
      (Or.inl (by linarith only [h7, D.ha]))
    intro h hh _
    have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh
    have hq : 0 ≤ ((h : ℝ) - 6) * ((h : ℝ) - 7) := by
      rcases le_or_gt h 6 with h6 | h6
      · have : (h : ℝ) ≤ 6 := by exact_mod_cast h6
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have : (7 : ℝ) ≤ h := by exact_mod_cast h6
        exact mul_nonneg (by linarith) (by linarith)
    have hmul := mul_lt_mul_of_pos_left h7 (show (0 : ℝ) < h * (h + 1 : ℝ) by positivity)
    linarith only [hy', hmul, mul_nonneg hq hy]
  · exact seven_early_sixteen D hy hp hz h2 hl hu
  · exact seven_early_growth D hy hp h25 hz hg hcase

end Erdos361.Reciprocal
