module

public import Erdos361.Exact.TenRiseSmallBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding three to nine projected windows

The rows below give the indices after the first zero of each word.
Each round bounds the scale from below, which certifies the word
budgets in the next round. Only the first two windows require a
monotonicity comparison.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {P : ℝ → ℝ} {a : ℝ}

private theorem few_words (h : TenRiseScale P a) {k : ℕ} (hk : (k : ℝ) * a ≤ 921 / 3080)
    (rows : List (List ℕ)) (hi : ∀ t ∈ rows, ∀ i ∈ t, i ≤ k)
    (hw : ∀ t ∈ rows,
      921 / 3080 + (t.map (fun i : ℕ => 921 / 3080 - (i : ℝ) * a)).sum ≤ 1 + a) :
    ∀ t ∈ rows, tenRiseZ P a 0 + (t.map (tenRiseZ P a)).sum ≤ a := by
  intro t ht
  refine h.word t (hw t ht) (fun i hi' => ?_)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi t ht i hi')) h.pos.le).trans hk

private theorem few_three (h : TenRiseScale P a) (ha : 921 / 12320 ≤ a)
    (hb : a < 5 / 56) : False := by
  have hk : ((3 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 3 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have h₁ : 1 / 12 ≤ a := by
    have hw := few_words h hk [[0, 1, 1], [1, 1, 2, 2], [2, 2, 2, 2, 2]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith only [hw, hm]
  have hw := few_words h hk [[0, 1, 2, 2], [1, 1, 1, 2]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₁])
  simp at hw
  linarith only [hw, hm, hb]

private theorem few_four (h : TenRiseScale P a) (ha : 921 / 15400 ≤ a)
    (hb : a ≤ 921 / 12320) : False := by
  have hk : ((4 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 4 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd := h.dec (show 0 ≤ 1 by decide)
  have h₁ : 51 / 784 ≤ a := by
    have hw := few_words h hk [[0, 0, 3], [1, 1, 1], [1, 1, 3, 3], [2, 2, 2, 2]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith only [hw, hm]
  have h₂ : 31 / 448 ≤ a := by
    have hw := few_words h hk [[0, 1, 3, 3], [1, 1, 2, 3], [1, 2, 2, 2], [1, 3, 3, 3, 3, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₁])
    simp at hw
    linarith only [hw, hm]
  have h₃ : 1 / 14 ≤ a := by
    have hw := few_words h hk [[0, 1, 1], [2, 2, 2, 3, 3, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₂])
    simp at hw
    linarith only [hw, hm, hd]
  have h₄ : 25 / 336 ≤ a := by
    have hw := few_words h hk
      [[0, 2, 2, 2], [1, 1, 1, 3], [1, 1, 2, 2], [3, 3, 3, 3, 3, 3, 3, 3, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₃])
    simp at hw
    linarith only [hw, hm]
  have hw := few_words h hk [[0, 1, 2, 3], [1, 1, 2, 3, 3], [2, 2, 2, 2, 2]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₄])
  simp at hw
  linarith only [hw, hm, hb]

private theorem few_five (h : TenRiseScale P a) (ha : 307 / 6160 ≤ a)
    (hb : a ≤ 921 / 15400) : False := by
  have hk : ((5 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 5 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have h₁ : 9 / 160 ≤ a := by
    have hw := few_words h hk
      [[1, 1, 1], [0, 1, 4, 4], [1, 2, 3, 3], [2, 2, 2, 3], [2, 3, 4, 4, 4, 4]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith only [hw, hm]
  have hw := few_words h hk [[0, 2, 2, 4], [1, 1, 3, 3], [1, 2, 2, 3], [2, 2, 4, 4, 4, 4, 4]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₁])
  simp at hw
  linarith only [hw, hm, hb]

private theorem few_six (h : TenRiseScale P a) (ha : 921 / 21560 ≤ a)
    (hb : a ≤ 307 / 6160) : False := by
  have hk : ((6 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 6 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd := h.dec (show 0 ≤ 1 by decide)
  have h₁ : 69 / 1456 ≤ a := by
    have hw := few_words h hk
      [[1, 2, 3, 5], [1, 2, 4, 4], [2, 3, 3, 3], [1, 4, 5, 5, 5, 5], [4, 4, 4, 5, 5, 5, 5]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith only [hw, hm, hd]
  have hw := few_words h hk
    [[1, 2, 2, 5], [2, 2, 3, 3], [1, 1, 4, 5, 5], [2, 2, 2, 5, 5], [2, 3, 3, 4, 4]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₁])
  simp at hw
  linarith only [hw, hm, hd, hb]

private theorem few_seven (h : TenRiseScale P a) (ha : 921 / 24640 ≤ a)
    (hb : a ≤ 921 / 21560) : False := by
  have hk : ((7 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 7 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd := h.dec (show 0 ≤ 1 by decide)
  have h₁ : 39 / 952 ≤ a := by
    have hw := few_words h hk
      [[1, 2, 4, 6], [2, 2, 3, 6], [2, 3, 3, 5], [2, 3, 4, 4], [1, 3, 5, 6, 6], [1, 4, 5, 5, 6]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith only [hw, hm, hd]
  have hw := few_words h hk
    [[1, 1, 2], [2, 2, 3, 5], [2, 2, 4, 5, 6], [3, 3, 3, 4, 6], [3, 4, 4, 5, 5, 6, 6]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₁])
  simp at hw
  linarith only [hw, hm, hd, hb]

private theorem few_eight (h : TenRiseScale P a) (ha : 307 / 9240 ≤ a)
    (hb : a ≤ 921 / 24640) : False := by
  have hk : ((8 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 8 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd := h.dec (show 0 ≤ 1 by decide)
  have h₁ : 45 / 1204 ≤ a := by
    have hw := few_words h hk
      [[1, 3, 4, 6], [2, 2, 4, 6], [1, 5, 5, 5, 7], [3, 3, 3, 7, 7], [3, 4, 6, 6, 6, 7],
       [4, 4, 4, 6, 7, 7]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith only [hw, hm, hd]
  have hw := few_words h hk
    [[1, 1, 3], [1, 2, 5, 5], [2, 2, 3, 7, 7], [2, 3, 3, 6, 7], [3, 3, 4, 4, 7],
     [4, 4, 4, 5, 6, 6], [1, 5, 6, 6, 6, 7, 7, 7]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [h₁])
  simp at hw
  linarith only [hw, hm, hd, hb]

private theorem few_nine (h : TenRiseScale P a) (ha : 921 / 30800 ≤ a)
    (hb : a ≤ 307 / 9240) : False := by
  have hk : ((9 : ℕ) : ℝ) * a ≤ 921 / 3080 := by norm_num; linarith
  have hm := h.total 9 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd := h.dec (show 0 ≤ 1 by decide)
  have hw := few_words h hk
    [[7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 7, 7], [2, 2, 6, 6],
     [3, 3, 5, 5], [4, 4, 4, 4]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
  simp at hw
  linarith only [hw, hm, hd, hb]

/-- The finite window bounds cover the scales up to 5/56. -/
theorem ten_rise_small_few (h : TenRiseScale P a) (ha : 921 / 30800 ≤ a)
    (hb : a < 5 / 56) : False := by
  rcases le_total a (307 / 9240) with h₉ | h₉
  · exact few_nine h ha h₉
  rcases le_total a (921 / 24640) with h₈ | h₈
  · exact few_eight h h₉ h₈
  rcases le_total a (921 / 21560) with h₇ | h₇
  · exact few_seven h h₈ h₇
  rcases le_total a (307 / 6160) with h₆ | h₆
  · exact few_six h h₇ h₆
  rcases le_total a (921 / 15400) with h₅ | h₅
  · exact few_five h h₆ h₅
  rcases le_total a (921 / 12320) with h₄ | h₄
  · exact few_four h h₅ h₄
  exact few_three h h₄ hb

end Erdos361.Reciprocal
