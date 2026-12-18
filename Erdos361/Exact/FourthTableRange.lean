module

public import Erdos361.Exact.FourthTransferDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both roundings and the competing prefix sizes on the fourth band -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {p N n : ℕ} {s l b : ℝ}

theorem FourthRange.plateau (h : FourthRange p s l b N n) (hs : s ≤ l) :
    30 * N ≤ 7 * n := by
  have h' : s ≤ 7 / 30 := by
    rcases h.hd.2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> linarith
  exact_mod_cast (show 30 * (N : ℝ) ≤ 7 * n by
    linarith only [h.hl, mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg n)])

theorem FourthRange.active (h : FourthRange p s l b N n) (hs : b ≤ s) :
    7 * n ≤ 30 * (N + 1) := by
  have h' : 7 / 30 ≤ s := by
    rcases h.hd.2 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> linarith
  exact_mod_cast (show 7 * (n : ℝ) ≤ 30 * (N + 1) by
    linarith only [h.hu, mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg n)])

theorem FourthRange.two (h : FourthRange p s l b N n) (ht : 2 / 9 ≤ s) (hs : s ≤ l) :
    2 * n / 9 - 1 ≤ N ∧ N ≤ 7 * n / 30 := by
  have he : 2 * n ≤ 9 * (N + 1) := by
    exact_mod_cast (show 2 * (n : ℝ) ≤ 9 * (N + 1) by
      linarith only [h.hu, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)])
  have := h.plateau hs
  omega

theorem FourthRange.join (h : FourthRange p s l b N n) (hp : p = 9) :
    l = 7 / 30 ∧ b = 7 / 30 ∧ 60060 ∣ n := by
  rcases h.hd.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he⟩
  · omega
  · omega
  · exact he

theorem FourthRange.low_plateau (h : FourthRange p s l b N n) (hs : s ≤ l) :
    n / 30 + 6 ≤ fourthTableLow p s l b N n := by
  unfold fourthTableLow
  rw [ite_eq_left hs]
  split
  · rename_i ha
    have h₁ := h.plateau hs
    have h₂ := h.active ha
    have h₃ := h.hd.1
    have h₄ := h.hn
    have ht : 5 ≤ triangularInverse (n - 4 * N + 5) := by
      by_contra! hf
      have := (triangularInverse_spec (n - 4 * N + 5)).2
      have := Nat.mul_le_mul (show triangularInverse (n - 4 * N + 5) + 1 ≤ 5 by omega)
        (show triangularInverse (n - 4 * N + 5) + 2 ≤ 6 by omega)
      omega
    omega
  · exact le_rfl

theorem FourthRange.high_active (h : FourthRange p s l b N n) (hs : b ≤ s) :
    n / 2 - n / 5 + 1 ≤ fourthTableHigh p s l b N n := by
  unfold fourthTableHigh
  rw [ite_eq_left hs]
  split
  · rename_i hl
    have := h.plateau hl
    have := h.hd.1
    omega
  · exact le_rfl

/-- Even at the common endpoint both candidate sizes are available
for the transfer after removing the outer pairs. -/
theorem fourth_need_of_table {A : Finset ℕ} (h : FourthRange p s l b N n)
    (hw : fourthTableLow p s l b N n ≤ A.card ∨
      fourthTableHigh p s l b N n ≤ A.card + (n / 2 - N)) :
    FourthNeed p s l b N n A := by
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    rcases hw with hw | hw
    · exact le_trans (by omega) ((h.low_plateau hs).trans hw)
    · rw [fourthTableHigh, ite_eq_left hs] at hw
      omega
  · intro hs
    rcases hw with hw | hw
    · rw [fourthTableLow, ite_eq_left hs] at hw
      omega
    · have := (h.high_active hs).trans hw
      have := h.upper
      omega
  · intro hl hu
    have hr : finalRampCount p 2 N n ≤ A.card := by
      simp only [fourthTableLow, fourthTableHigh, ite_eq_right hl.not_ge,
        ite_eq_right hu.not_ge] at hw
      omega
    rcases h.hd.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      norm_num [finalRampCount, sum_range_succ] at hr ⊢ <;> omega

end Erdos361.Reciprocal
