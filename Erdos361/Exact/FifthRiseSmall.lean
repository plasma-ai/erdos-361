module

public import Erdos361.Exact.FifthRiseConductor
import Erdos361.Exact.FifthRiseSmallSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Six or more windows on the rise to two fifths

Pair successive windows in reverse below the anchor. The conductor
bound or the width above the minimum usually suffices for the
remaining prefix. At four transitions use words containing the
interior cutoff and windows descending from the anchor.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- The retained prefix must supply the mass left after pairing. -/
private theorem fifth_rise_reverse (D : FifthRiseData U S P a r s) (k : ℕ)
    {t : ℝ} (ht : t ≤ 23 / 60) (hg : 4 * t - 1 ≤ (2 * (k : ℝ) - 1) * a) :
    t - 3 / 10 - k * a / 4 ≤ P (t - k * a) := by
  have hw := reverseWindows D.hP.toIsProfile D.ha.le (fifth_rise_pair D) t k
    (by linarith only [ht, D.ha]) hg
  rw [sum_windowMass_range] at hw
  linarith only [hw, D.hm, profile_sub_le D.hP.toIsProfile (ht.trans D.hl.le)]

/-- Pair down from the anchor when the cost of the retained prefix
is strictly below the required mass throughout its range. -/
private theorem fifth_rise_untrimmed (D : FifthRiseData U S P a r s) (k : ℕ)
    (hg : 8 / 15 ≤ (2 * (k : ℝ) - 1) * a)
    (hl : 67 / 1000 ≤ 23 / 60 - k * a) (hu : 23 / 60 - k * a ≤ 7 / 50) : False := by
  let t := 23 / 60 - k * a
  have hw : t / 4 - 1 / 80 ≤ P t := by
    unfold t
    linarith only [fifth_rise_reverse D k le_rfl (by linarith)]
  have hp := fifth_rise_conductor D (show 1 / 20 ≤ t by unfold t; linarith)
    le_rfl (by unfold t; linarith)
  change 67 / 1000 ≤ t at hl
  change t ≤ 7 / 50 at hu
  have hden : 53 / 50 ≤ 1 + t - t ^ 2 / 4 := by
    nlinarith only [hl, mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hu)]
  have h := (le_div_iff₀ (by linarith : 0 < 1 + t - t ^ 2 / 4)).mp (hw.trans hp)
  have hc := (mul_le_mul_of_nonneg_left hden (show 0 ≤ t / 4 - 1 / 80 by linarith)).trans h
  nlinarith only [hc, hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

/-- Lower the top endpoint to fit the pair budget and bound the
retained prefix at a common upper endpoint. -/
private theorem fifth_rise_trimmed (D : FifthRiseData U S P a r s) (k : ℕ) (B : ℝ)
    (hg : (2 * (k : ℝ) - 1) * a ≤ 8 / 15) (hl : 1 / 20 ≤ B) (hu : B ≤ 2 / 5)
    (he : 1 / 4 - (2 * k + 1) * a / 4 ≤ B)
    (hq : B * B / (1 + B - B ^ 2 / 4) < ((k : ℝ) - 1) * a / 4 - 1 / 20) : False := by
  let t := 1 / 4 + (2 * (k : ℝ) - 1) * a / 4
  have hw := fifth_rise_reverse D k (show t ≤ 23 / 60 by unfold t; linarith)
    (by unfold t; linarith)
  have hp := (profile_monotone D.hP.toIsProfile
    (show t - k * a ≤ B by unfold t; linarith)).trans (fifth_rise_conductor D hl le_rfl hu)
  unfold t at hw hp
  linarith only [hw, hp, hq]

/-- When the remaining prefix approaches the minimum, count its available sites. -/
private theorem fifth_rise_bottom (D : FifthRiseData U S P a r s) (k : ℕ)
    (hg : 8 / 15 ≤ (2 * (k : ℝ) - 1) * a)
    (hl : 3 / 10 < (1 + 3 * (k : ℝ) / 4) * a) (hu : k * a / 4 < 1 / 12) : False := by
  have hw := fifth_rise_reverse D k le_rfl (by linarith)
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  rcases le_total (23 / 60 - k * a) a with h | h
  · linarith only [hw, hu, hz _ h]
  linarith only [hw, hl, hz a le_rfl, profile_sub_le D.hP.toIsProfile h]

private theorem fifth_rise_small_nine (D : FifthRiseData U S P a r s)
    (ha : 39 / 1000 ≤ a) (hb : a ≤ 1 / 25) : False := by
  have hm := fifth_rise_small_sum D 9 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have h₀ := fifth_rise_small_mono D (show 0 ≤ 1 by decide)
  have h₂ := fifth_rise_small_mono D (show 2 ≤ 3 by decide)
  have h₃ := fifth_rise_small_mono D (show 3 ≤ 4 by decide)
  have hp := fifth_rise_small_pair D 3 4 (by norm_num [fifthRiseCut]; linarith)
  have hw := fifth_rise_small_words D (k := 8) (by norm_num; linarith)
    [[1, 2], [3, 5, 5], [2, 6, 7, 8]] (by decide)
    (by norm_num [fifthRiseCut, List.forall_mem_cons]; split_ands <;> linarith only [D.hr, ha])
  simp at hw
  linarith only [hm, h₀, h₂, h₃, hp, hw, hb]

private theorem fifth_rise_small_eight (D : FifthRiseData U S P a r s)
    (ha : 9 / 200 ≤ a) (hb : a ≤ 47 / 1000) : False := by
  have hm := fifth_rise_small_sum D 8 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have h₀ := fifth_rise_small_mono D (show 0 ≤ 1 by decide)
  have hp := fifth_rise_small_pair D 3 3 (by norm_num [fifthRiseCut]; linarith)
  have hw := fifth_rise_small_words D (k := 7) (by norm_num; linarith)
    [[1, 3, 7], [2, 4, 5], [1, 6, 7, 7, 7], [3, 6, 6, 6, 7]] (by decide)
    (by norm_num [fifthRiseCut, List.forall_mem_cons]; split_ands <;> linarith only [D.hr, ha])
  simp at hw
  linarith only [hm, h₀, hp, hw, hb]

private theorem fifth_rise_small_six (D : FifthRiseData U S P a r s)
    (ha : 1 / 18 ≤ a) (hb : a < 3 / 52) : False := by
  have hm := fifth_rise_small_sum D 6 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have h₀ := fifth_rise_small_mono D (show 0 ≤ 1 by decide)
  have hw := fifth_rise_small_words D (k := 5) (by norm_num; linarith)
    [[1, 1], [2, 3, 4], [1, 5, 5, 5]] (by decide)
    (by norm_num [fifthRiseCut, List.forall_mem_cons]; split_ands <;> linarith only [D.hr, ha])
  simp at hw
  linarith only [hm, h₀, hw, hb]

/-- Pair ten down to seven windows, using projected words at the
last two transitions. -/
private theorem fifth_rise_small_low (D : FifthRiseData U S P a r s)
    (ha : 3 / 100 < a) (hb : a ≤ 47 / 1000) : False := by
  rcases le_or_gt a (63 / 2000) with h₁ | h₁
  · apply fifth_rise_untrimmed D 10 <;> push_cast <;> linarith
  rcases le_or_gt a (7 / 200) with h₂ | h₂
  · apply fifth_rise_untrimmed D 9 <;> push_cast <;> linarith
  rcases le_or_gt a (8 / 225) with h₃ | h₃
  · apply fifth_rise_trimmed D 8 (81 / 800) <;> norm_num <;> linarith
  rcases le_or_gt a (39 / 1000) with h₄ | h₄
  · apply fifth_rise_untrimmed D 8 <;> push_cast <;> linarith
  rcases le_or_gt a (1 / 25) with h₅ | h₅
  · exact fifth_rise_small_nine D h₄.le h₅
  rcases le_or_gt a (8 / 195) with h₆ | h₆
  · apply fifth_rise_trimmed D 7 (1 / 10) <;> norm_num <;> linarith
  rcases le_or_gt a (9 / 200) with h₇ | h₇
  · apply fifth_rise_untrimmed D 7 <;> push_cast <;> linarith
  exact fifth_rise_small_eight D h₇.le hb

/-- Above three hundredths, six or more periods cannot fit below
the interior cutoff. -/
theorem fifth_rise_small (D : FifthRiseData U S P a r s)
    (ha : 3 / 100 < a) (hb : 6 * a ≤ r) : False := by
  rcases le_or_gt a (47 / 1000) with h₈ | h₈
  · exact fifth_rise_small_low D ha h₈
  rcases le_or_gt a (8 / 165) with h₉ | h₉
  · apply fifth_rise_trimmed D 6 (389 / 4000) <;> norm_num <;> linarith
  rcases le_or_gt a (527 / 10000) with h₁₀ | h₁₀
  · apply fifth_rise_untrimmed D 6 <;> push_cast <;> linarith
  rcases le_or_gt a (3 / 55) with h₁₁ | h₁₁
  · exact fifth_rise_small_seven D h₁₀.le h₁₁
  rcases lt_or_ge a (1 / 18) with h₁₂ | h₁₂
  · apply fifth_rise_bottom D 6 <;> push_cast <;> linarith
  rcases lt_or_ge a (3 / 52) with h₁₃ | h₁₃
  · exact fifth_rise_small_six D h₁₂ h₁₃
  rcases le_or_gt a (8 / 135) with h₁₄ | h₁₄
  · apply fifth_rise_trimmed D 5 (19 / 208) <;> norm_num <;> linarith
  rcases le_or_gt a (79 / 1250) with h₁₅ | h₁₅
  · apply fifth_rise_untrimmed D 5 <;> push_cast <;> linarith
  apply fifth_rise_bottom D 5 <;> push_cast <;> linarith [D.hr]

end Erdos361.Reciprocal
