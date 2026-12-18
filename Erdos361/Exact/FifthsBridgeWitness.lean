module

public import Erdos361.Exact.FinalSwitchBands
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr

/-! # Adding one site to the truncated bands of order seven -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private def fifthsBridgeBands (a b c V N : ℕ) :=
  Icc a V ∪ Icc b (2 * V) ∪ Icc c N

/-- The third band stops before 3V, so only V and 2V cost an allowance
in the upper estimate. The resulting deficit is at least two. -/
private theorem fifths_bridge_avoids {a b c V N d₁ d₃ : ℕ}
    (hn : 7 * V = 4 * b) (hN : N < 3 * V) (h₁ : 2 * b + 1 ≤ 4 * a + d₁) (h₁' : d₁ ≤ 4)
    (h₃ : 3 * (2 * b + 1) ≤ 4 * c + d₃) (h₃' : d₃ ≤ 4) (hd : d₁ + 2 + d₃ ≤ 7) :
    Avoids (insert 1 (fifthsBridgeBands a b c V N)) (7 * V) := by
  intro B hB hs
  let C := B.erase 1
  have hC : C ⊆ fifthsBridgeBands a b c V N := by
    intro x hx
    exact (mem_insert.mp (mem_powerset.mp hB (mem_of_mem_erase hx))).resolve_left
      (ne_of_mem_erase hx)
  have hsum : (∑ x ∈ C, x) ≤ 7 * V ∧ 7 * V ≤ (∑ x ∈ C, x) + 1 := by
    by_cases h : 1 ∈ B
    · have : (∑ x ∈ C, x) + 1 = 7 * V := (sum_erase_add _ _ h).trans hs
      omega
    · simp [C, erase_eq_of_notMem h, hs]
  have hlabel (x : ℕ) (hx : x ∈ C) :
      ∃ j : ℕ, j * (2 * b + 1) ≤ 4 * x + (if x = a then d₁ else 0) +
        (if x = b then 2 else 0) + (if x = c then d₃ else 0) ∧
        3 * x ≤ j * (3 * V - 1) + (if x = V then 1 else 0) + (if x = 2 * V then 2 else 0) := by
    have h := hC hx
    simp only [fifthsBridgeBands, mem_union, mem_Icc] at h
    rcases h with (h | h) | h
    · exact ⟨1, by split <;> omega, by split <;> omega⟩
    · refine ⟨2, ?_, ?_⟩
      · by_cases he : x = b <;> simp only [he, ite_true, ite_false] <;> omega
      · by_cases he : x = 2 * V <;> simp only [he, ite_true, ite_false] <;> omega
    · refine ⟨3, ?_, by omega⟩
      by_cases he : x = c <;> simp only [he, ite_true, ite_false] <;> omega
  choose! j hj using hlabel
  have h₇ : ∑ x ∈ C, j x ≤ 7 := by
    have h := sum_le_sum (fun x hx => (hj x hx).1)
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum C (fun x => x) 4, sum_ite_eq'] at h
    have h' : (∑ x ∈ C, j x) * (2 * b + 1) ≤ 4 * (7 * V) + d₁ + 2 + d₃ := by
      apply h.trans
      gcongr <;> (try split_ifs) <;> omega
    by_contra! hh
    have := Nat.mul_le_mul_right (2 * b + 1) hh
    omega
  have h := sum_le_sum (fun x hx => (hj x hx).2)
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum C (fun x => x) 3, sum_ite_eq'] at h
  have h' : 3 * (∑ x ∈ C, x) ≤ 7 * (3 * V - 1) + 1 + 2 := by
    apply h.trans
    gcongr <;> split <;> omega
  omega

theorem fifths_bridge_witness {n N : ℕ} (hd : 420 ∣ n) (hn : 1000 ≤ n)
    (hl : 2 * n ≤ 5 * N) (hu : N < 3 * n / 7) :
    N - 9 * n / 28 + 4 ≤ intervalMaximumSize N n := by
  obtain ⟨w, rfl⟩ := hd
  let U := 105 * w / 2
  let p := w % 2
  have he : 2 * U + p = 105 * w := by unfold U p; omega
  have hp : p ≤ 1 := by unfold p; omega
  have ha : Avoids (insert 1 (fifthsBridgeBands U (105 * w) (3 * U + 2 * p) (60 * w) N))
      (7 * (60 * w)) := by
    apply fifths_bridge_avoids (d₁ := 1 + 2 * p) (d₃ := 3 - 2 * p) <;> omega
  have h := le_intervalMaximumSize (E := N) (by
    intro x hx
    simp only [mem_insert, fifthsBridgeBands, mem_union, mem_Icc] at hx ⊢
    omega) ha
  have h₁ : 1 ∉ fifthsBridgeBands U (105 * w) (3 * U + 2 * p) (60 * w) N := by
    simp only [fifthsBridgeBands, mem_union, mem_Icc]; omega
  have h₂ : Disjoint (Icc U (60 * w)) (Icc (105 * w) (2 * (60 * w))) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_Icc] at hx hy
    omega
  have h₃ : Disjoint (Icc U (60 * w) ∪ Icc (105 * w) (2 * (60 * w)))
      (Icc (3 * U + 2 * p) N) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [mem_union, mem_Icc] at hx hy
    omega
  rw [card_insert_of_notMem h₁, fifthsBridgeBands, card_union_of_disjoint h₃,
    card_union_of_disjoint h₂, show 7 * (60 * w) = 420 * w by omega] at h
  simp only [Nat.card_Icc] at h
  omega

end Erdos361.Reciprocal
