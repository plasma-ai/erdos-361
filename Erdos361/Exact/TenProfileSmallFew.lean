module

public import Erdos361.Exact.TenProfileSmallBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding three to seven projected windows

The rows below give the indices after the first zero of each word.
The lower scale endpoint certifies all word budgets. The upper endpoint
and the decreasing window masses turn the projected bounds into a
strict contradiction with the total mass.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {P : ℝ → ℝ} {a : ℝ}

private theorem few_words (h : TenScale P a) {k : ℕ} (hk : (k : ℝ) * a ≤ 3 / 10)
    (rows : List (List ℕ)) (hi : ∀ t ∈ rows, ∀ i ∈ t, i ≤ k)
    (hw : ∀ t ∈ rows, 3 / 10 + (t.map (fun i : ℕ => 3 / 10 - (i : ℝ) * a)).sum ≤ 1 + a) :
    ∀ t ∈ rows, tenZ P a 0 + (t.map (tenZ P a)).sum ≤ a := by
  intro t ht
  refine h.word t (hw t ht) (fun i hi' => ?_)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi t ht i hi')) h.pos.le).trans hk

private theorem few_three (h : TenScale P a) (ha : 3 / 40 ≤ a) (hb : a ≤ 19 / 220) :
    False := by
  have hk : ((3 : ℕ) : ℝ) * a ≤ 3 / 10 := by norm_num; linarith
  have hm := h.total 3 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  rcases le_or_gt a (2 / 25) with hu0 | hl0
  · have hw := few_words h hk [[1, 1, 2, 2], [0, 0, 2], [0, 1, 1]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith
  have hw := few_words h hk [[1, 2, 2, 2, 2], [0, 1, 1]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl0])
  simp at hw
  linarith

private theorem few_four (h : TenScale P a) (ha : 3 / 50 ≤ a) (hb : a ≤ 3 / 40) :
    False := by
  have hk : ((4 : ℕ) : ℝ) * a ≤ 3 / 10 := by norm_num; linarith
  have hm := h.total 4 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hd2 := h.dec (show 2 ≤ 3 by decide)
  rcases le_or_gt a (51 / 800) with hu0 | hl0
  · have hw := few_words h hk [[0, 1, 2], [1, 1, 1], [2, 2, 2, 2], [1, 3, 3, 3, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith
  rcases le_or_gt a (27 / 400) with hu1 | hl1
  · have hw := few_words h hk [[0, 2, 2, 3], [1, 1, 2, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl0])
    simp at hw
    linarith
  rcases le_or_gt a (57 / 800) with hu2 | hl2
  · have hw := few_words h hk [[0, 1, 1], [1, 2, 2, 3, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl1])
    simp at hw
    linarith
  rcases le_or_gt a (231 / 3200) with hu3 | hl3
  · have hw := few_words h hk [[0, 1, 1], [1, 1, 3, 3, 3], [2, 2, 2, 2, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl2])
    simp at hw
    linarith
  rcases le_or_gt a (117 / 1600) with hu4 | hl4
  · have hw := few_words h hk [[0, 0, 2], [1, 1, 2, 2], [1, 3, 3, 3, 3, 3, 3]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl3])
    simp at hw
    linarith
  have hw := few_words h hk [[0, 1, 1], [0, 1, 3, 3, 3], [1, 1, 2, 3, 3], [2, 2, 2, 2, 2]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl4])
  simp at hw
  linarith

private theorem few_five (h : TenScale P a) (ha : 1 / 20 ≤ a) (hb : a ≤ 3 / 50) :
    False := by
  have hk : ((5 : ℕ) : ℝ) * a ≤ 3 / 10 := by norm_num; linarith
  have hm := h.total 5 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hd2 := h.dec (show 2 ≤ 3 by decide)
  have hd3 := h.dec (show 3 ≤ 4 by decide)
  rcases le_or_gt a (11 / 200) with hu0 | hl0
  · have hw := few_words h hk [[0, 1, 4, 4], [1, 1, 3, 4], [2, 2, 2, 3], [1, 3, 3, 4, 4]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith
  rcases le_or_gt a (23 / 400) with hu1 | hl1
  · have hw := few_words h hk [[0, 1, 2], [1, 1, 1], [2, 2, 3, 4, 4, 4], [2, 3, 3, 3, 4, 4]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl0])
    simp at hw
    linarith
  have hw := few_words h hk [[1, 1, 1], [0, 1, 4, 4, 4], [1, 2, 3, 3, 4], [2, 2, 2, 3, 4]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl1])
  simp at hw
  linarith

private theorem few_six (h : TenScale P a) (ha : 3 / 70 ≤ a) (hb : a ≤ 1 / 20) :
    False := by
  have hk : ((6 : ℕ) : ℝ) * a ≤ 3 / 10 := by norm_num; linarith
  have hm := h.total 6 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hd2 := h.dec (show 2 ≤ 3 by decide)
  have hd3 := h.dec (show 3 ≤ 4 by decide)
  have hd4 := h.dec (show 4 ≤ 5 by decide)
  rcases le_or_gt a (13 / 280) with hu0 | hl0
  · have hw := few_words h hk [[1, 2, 3, 5], [1, 2, 4, 4], [2, 3, 3, 5, 5]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith
  have hw := few_words h hk [[1, 1, 3, 5], [1, 1, 4, 4], [2, 2, 2, 4], [2, 3, 4, 4, 5, 5], [3, 3, 3, 4, 5, 5]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl0])
  simp at hw
  linarith

private theorem few_seven (h : TenScale P a) (ha : 3 / 80 ≤ a) (hb : a ≤ 3 / 70) :
    False := by
  have hk : ((7 : ℕ) : ℝ) * a ≤ 3 / 10 := by norm_num; linarith
  have hm := h.total 7 (by norm_num; linarith)
  norm_num [Finset.sum_range_succ] at hm
  have hd0 := h.dec (show 0 ≤ 1 by decide)
  have hd1 := h.dec (show 1 ≤ 2 by decide)
  have hd2 := h.dec (show 2 ≤ 3 by decide)
  have hd3 := h.dec (show 3 ≤ 4 by decide)
  have hd4 := h.dec (show 4 ≤ 5 by decide)
  have hd5 := h.dec (show 5 ≤ 6 by decide)
  rcases le_or_gt a (9 / 224) with hu0 | hl0
  · have hw := few_words h hk [[1, 1, 3], [2, 3, 4, 4], [1, 4, 5, 5, 6], [2, 3, 5, 5, 6]]
      (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [ha])
    simp at hw
    linarith
  have hw := few_words h hk [[1, 1, 2], [2, 2, 4, 5, 6], [3, 3, 3, 4, 6], [1, 4, 5, 5, 6, 6]]
    (by decide) (by norm_num [List.forall_mem_cons]; split_ands <;> linarith only [hl0])
  simp at hw
  linarith

/-- The finite window bounds extend to their common endpoints. -/
theorem ten_small_few (h : TenScale P a) (ha : 3 / 80 ≤ a) (hb : a ≤ 19 / 220) : False := by
  rcases le_or_gt a (3 / 70) with ha' | ha'
  · exact few_seven h ha ha'
  rcases le_or_gt a (1 / 20) with ha'' | ha''
  · exact few_six h ha'.le ha''
  rcases le_or_gt a (3 / 50) with h₅ | h₅
  · exact few_five h ha''.le h₅
  rcases le_or_gt a (3 / 40) with h₄ | h₄
  · exact few_four h h₅.le h₄
  exact few_three h h₄.le hb

end Erdos361.Reciprocal
