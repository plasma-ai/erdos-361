module

public import Erdos361.Exact.ElevenExtendLevBase
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The five short prefixes at eleven thirty-sixths -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {a p t : ℝ}

/-- The first strip uses up to fifteen sums. The reflected endpoint
excludes steps two, three and five even when the target test is tight. -/
theorem eleven_extend_lev_first (ha : 327 / 5000 ≤ a) (hb : a ≤ 4 / 55) (hp : a / 12 ≤ p)
    (h : ElevenExtendLev a (1 / 2 - 11 / 36 - 3 * a / 2) p (11 / 36)) : False := by
  obtain ⟨d, j, w, hd, hj, hw, hpack, hwidth, hfill⟩ := h
  have hdj : d * j ≤ 5 := by
    by_contra! h
    have h₆ : (6 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₆ (show 0 ≤ p by linarith)]
  have hd₅ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₅ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · have h₁₃ := (hfill 13 (by decide)).1 (by decide) (by decide)
    have h₁₄ := (hfill 14 (by decide)).1 (by decide) (by decide)
    have h₁₅ := (hfill 15 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃ h₁₄ h₁₅
    specialize h₁₃ (by linarith)
    specialize h₁₄ (by linarith)
    linarith [h₁₅ (by linarith)]
  · have h₁₃ := (hfill 13 (by decide)).1 (by decide) (by decide)
    have h₁₄ := (hfill 14 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃ h₁₄
    specialize h₁₃ (by linarith)
    linarith [h₁₄ (by linarith)]
  · have h₁₃ := (hfill 13 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃
    linarith [h₁₃ (by linarith)]
  · have h₁₃ := (hfill 13 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃
    linarith [h₁₃ (by linarith)]
  · have h₁₃ := (hfill 13 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₃
    linarith [h₁₃ (by linarith)]
  · have h₁₄ := (hfill 14 (by decide)).1 (by decide) (by decide)
    have h₉ := (hfill 9 (by decide)).2
    norm_num at hpack hwidth h₁₄ h₉
    have hlo : 1 ≤ 14 * a + 2 * w - 4 * p := by
      by_contra! h
      linarith [h₁₄ h]
    linarith [h₉ (by linarith)]
  · have h₁₂ := (hfill 12 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₂
    linarith [h₁₂ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).2
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₁₂ := (hfill 12 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₂
    linarith [h₁₂ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).2
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]

/-- In the two strips using a prefix two periods below the cutoff,
the tenfold interval can meet the target only at its left endpoint. -/
theorem eleven_extend_lev_two (ha : 4 / 55 ≤ a) (hb : a < 6 / 55)
    (ht : t = 67 / 220 ∧ a ≤ 2 / 27 ∨ t = 11 / 36)
    (hp : t - 1 / 4 - a / 2 ≤ p) (h : ElevenExtendLev a (t - 2 * a) p (11 / 36)) :
    t = 11 / 36 ∧ a = 1 / 10 ∧ p = 1 / 180 := by
  obtain ⟨d, j, w, hd, hj, hw, hpack, hwidth, hfill⟩ := h
  have hl : 67 / 220 ≤ t := by rcases ht with h | h <;> linarith
  have hu : t ≤ 11 / 36 := by rcases ht with h | h <;> linarith
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have h₅ : (5 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₅ (show 0 ≤ p by linarith)]
  have hd₄ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₄ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · norm_num at hpack hwidth
    rcases ht with ⟨rfl, h⟩ | rfl
    · have h₁₂ := (hfill 12 (by decide)).1 (by decide) (by decide)
      norm_num at h₁₂
      linarith [h₁₂ (by linarith)]
    have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    have h₁₁ := (hfill 11 (by decide)).1 (by decide) (by decide)
    norm_num at h₁₀ h₁₁
    have hlo : 1 ≤ 10 * a + 2 * w - 2 * p := by
      by_contra! h
      specialize h₁₀ h
      linarith [h₁₁ (by linarith)]
    exact ⟨rfl, by linarith, by linarith⟩
  · have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₁₀ := (hfill 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := (hfill 9 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]
  · have h₈ := (hfill 8 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₈
    linarith [h₈ (by linarith)]

/-- One period below the cutoff, the reflected fivefold interval
excludes the final step-two possibility. -/
theorem eleven_extend_lev_one (ha : 6 / 55 ≤ a) (hb : a < 5 / 36)
    (ht : t = 67 / 220 ∧ a ≤ 1 / 9 ∨ t = 11 / 36 ∧ 1 / 9 ≤ a)
    (hp : (3 * (t - 1 / 4) - a) / 2 ≤ p) (h : ElevenExtendLev a (t - a) p (11 / 36)) :
    False := by
  obtain ⟨d, j, w, hd, hj, hw, hpack, hwidth, hfill⟩ := h
  have hl : 67 / 220 ≤ t := by rcases ht with h | h <;> linarith
  have hu : t ≤ 11 / 36 := by rcases ht with h | h <;> linarith
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ p by linarith)]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j <;> try omega
  · have h₇ := (hfill 7 (by decide)).1 (by decide) (by decide)
    have h₈ := (hfill 8 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₇ h₈
    specialize h₇ (by linarith)
    linarith [h₈ (by linarith)]
  · have h₇ := (hfill 7 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₇
    rcases ht with h | h <;> linarith [h₇ (by linarith)]
  · have h₇ := (hfill 7 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₇
    linarith [h₇ (by linarith)]
  · have h₅ := (hfill 5 (by decide)).2
    norm_num at hpack hwidth h₅
    rcases ht with h | h <;> linarith [h₅ (by linarith)]
  · have h₆ := (hfill 6 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₆
    linarith [h₆ (by linarith)]

end Erdos361.Reciprocal
