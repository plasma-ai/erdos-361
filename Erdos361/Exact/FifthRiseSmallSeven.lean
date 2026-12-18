module

public import Erdos361.Exact.FifthRiseSmallWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Seven windows below the order-five rise -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Split where both families of projected words fit the budget.
On each side their total cost is strictly below one twelfth. -/
theorem fifth_rise_small_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a r s : ℝ} (D : FifthRiseData U S P a r s)
    (ha : 527 / 10000 ≤ a) (hb : a ≤ 3 / 55) : False := by
  have hr := D.hr
  have hsum := fifth_rise_small_sum D 7 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hsum
  have hpos (i : ℕ) (hi : i ≤ 6) : 0 ≤ fifthRiseCut a i := by
    have hi' : (i : ℝ) ≤ 6 := by exact_mod_cast hi
    unfold fifthRiseCut
    linarith [mul_le_mul_of_nonneg_right hi' D.ha.le]
  have h₂₃ := fifth_rise_small_pair D 2 3 (by norm_num [fifthRiseCut]; linarith)
  rcases le_or_gt a (537 / 10000) with h | h
  · have hm := fifth_rise_small_mono D (by decide : 0 ≤ 1)
    have h₁ := fifth_rise_small_word D [1, 1] (fun i hi => hpos i (by simp at hi; omega))
      (by norm_num [fifthRiseCut]; linarith)
    have h₂ := fifth_rise_small_word D [2, 3, 6, 6] (fun i hi => hpos i (by simp at hi; omega))
      (by norm_num [fifthRiseCut]; linarith)
    have h₃ := fifth_rise_small_word D [4, 4, 5, 5, 6]
      (fun i hi => hpos i (by simp at hi; omega)) (by norm_num [fifthRiseCut]; linarith)
    norm_num at h₁ h₂ h₃
    linarith only [hsum, h₂₃, hm, h, h₁, h₂, h₃]
  · have h₁₄ := fifth_rise_small_pair D 1 4 (by norm_num [fifthRiseCut]; linarith)
    have h₁ := fifth_rise_small_word D [1, 2, 6] (fun i hi => hpos i (by simp at hi; omega))
      (by norm_num [fifthRiseCut]; linarith)
    have h₂ := fifth_rise_small_word D [2, 3, 4] (fun i hi => hpos i (by simp at hi; omega))
      (by norm_num [fifthRiseCut]; linarith)
    have h₃ := fifth_rise_small_word D [3, 3, 6, 6, 6]
      (fun i hi => hpos i (by simp at hi; omega)) (by norm_num [fifthRiseCut]; linarith)
    have h₄ := fifth_rise_small_word D [4, 5, 5, 5, 5]
      (fun i hi => hpos i (by simp at hi; omega)) (by norm_num [fifthRiseCut]; linarith)
    norm_num at h₁ h₂ h₃ h₄
    linarith only [hsum, h₂₃, h₁₄, hb, h₁, h₂, h₃, h₄]

end Erdos361.Reciprocal
