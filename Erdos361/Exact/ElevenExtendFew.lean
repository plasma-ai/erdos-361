module

public import Erdos361.Exact.ElevenExtendWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four to six windows at the minimum scale

Compare the minimum with the total mass s - 1/4. At each lower
endpoint the listed words satisfy the budget. Their projected
bounds and the decreasing window masses then make the total
too small throughout that range.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {P : ℝ → ℝ} {a s : ℝ}

private theorem few_words (h : ElevenScale P a s a) {k : ℕ} (hk : (k : ℝ) * a ≤ s)
    (rows : List (List ℕ)) (hi : ∀ t ∈ rows, ∀ i ∈ t, i ≤ k)
    (hw : ∀ t ∈ rows, s + (t.map (fun i : ℕ => s - (i : ℝ) * a)).sum ≤ 1 + a) :
    ∀ t ∈ rows, elevenZ P s a 0 + (t.map (elevenZ P s a)).sum ≤ a := by
  intro t ht
  refine h.word t (hw t ht) (fun i hi' => ?_)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi t ht i hi')) h.pos.le).trans hk

private theorem few_four (h : ElevenScale P a s a) (hl : 11 / 36 ≤ s)
    (ha : 11 / 10 * (s - 1 / 4) ≤ a) (hb : a ≤ 327 / 5000) : False := by
  have hk : ((3 : ℕ) : ℝ) * a ≤ s := by norm_num; linarith
  have hm := h.total 4 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hw := few_words h hk [[1, 1, 1], [0, 2, 3, 3], [2, 2, 2, 2]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl, ha])
  simp at hw
  linarith

private theorem few_five (h : ElevenScale P a s a) (hl : 11 / 36 ≤ s) (hu : s ≤ 4 / 13)
    (ha : 11 / 12 * (s - 1 / 4) ≤ a) (hb : a ≤ 11 / 10 * (s - 1 / 4)) : False := by
  have hk : ((4 : ℕ) : ℝ) * a ≤ s := by norm_num; linarith
  have hm := h.total 5 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hd2 := h.dec (show 2 ≤ 3 by decide)
  have hd3 := h.dec (show 3 ≤ 4 by decide)
  rcases lt_or_ge a (s - 1 / 4) with hu₀ | hl₀
  · have hw := few_words h hk [[1, 2, 3, 4]]
      (by decide) (by norm_num [List.forall_mem_cons]; linarith only [hl, ha])
    simp at hw
    linarith
  rcases le_or_gt a (15 / 14 * (s - 1 / 4)) with hu₁ | hl₁
  · have hw := few_words h hk [[1, 1, 1], [0, 2, 4, 4, 4], [2, 2, 3, 3, 4]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl, hl₀])
    simp at hw
    linarith
  have hw := few_words h hk [[0, 2, 3, 3], [1, 1, 3, 3], [1, 2, 2, 4, 4]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl, hl₁])
  simp at hw
  linarith

private theorem few_six (h : ElevenScale P a s a) (hl : 11 / 36 ≤ s) (hu : s ≤ 4 / 13)
    (ha : s ≤ 7 * a) (hb : a ≤ 11 / 12 * (s - 1 / 4)) : False := by
  have hk : ((5 : ℕ) : ℝ) * a ≤ s := by norm_num; linarith
  have hm := h.total 6 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hd2 := h.dec (show 2 ≤ 3 by decide)
  have hd3 := h.dec (show 3 ≤ 4 by decide)
  have hd4 := h.dec (show 4 ≤ 5 by decide)
  rcases le_or_gt a (5 / 6 * (s - 1 / 4)) with hu₀ | hl₀
  · have hw := few_words h hk [[1, 2, 4, 5], [3, 3, 3, 3], [2, 3, 4, 5, 5]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hu, ha])
    simp at hw
    linarith
  rcases le_or_gt a (9 / 10 * (s - 1 / 4)) with hu₁ | hl₁
  · have hw := few_words h hk [[1, 1, 2], [1, 2, 4, 5, 5], [2, 2, 3, 5, 5], [3, 3, 3, 4, 4]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl, hl₀])
    simp at hw
    linarith
  have hw := few_words h hk [[1, 1, 2], [1, 2, 4, 4, 5], [1, 3, 3, 4, 5]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl, hl₁])
  simp at hw
  linarith

theorem eleven_extend_few (h : ElevenScale P a s a) (hl : 11 / 36 ≤ s) (hu : s ≤ 4 / 13)
    (ha : s ≤ 7 * a) (hb : a ≤ 327 / 5000) : False := by
  rcases le_total a (11 / 12 * (s - 1 / 4)) with h₆ | h₅
  · exact few_six h hl hu ha h₆
  rcases le_total a (11 / 10 * (s - 1 / 4)) with h₅' | h₄
  · exact few_five h hl hu h₅ h₅'
  · exact few_four h hl h₄ hb

end Erdos361.Reciprocal
