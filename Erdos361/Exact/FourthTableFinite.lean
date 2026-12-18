module

public import Erdos361.Exact.FourthTableRange
import Erdos361.Exact.FourthTableTies
import Erdos361.Exact.FourthLocalPlateauLow
import Erdos361.Exact.FourthLocalPlateauHigh
import Erdos361.Exact.FourthLocalActive
import Erdos361.Exact.FourthLocalPrime
import Erdos361.Exact.FourthLocalTwoLow
import Erdos361.Exact.FourthLocalTwoHigh
import Erdos361.Exact.FourthLocalNine
import Erdos361.Exact.FourthLocalOdd
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.Linarith

/-!
# Exact finite counts from fourth-band stability

Only the common endpoint needs a different rounding hypothesis
on the two sides. The low cutoff there is 7n/30, while the prefix
on the reflected side ends one site earlier.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {p N n : ℕ} {s l b : ℝ}

private theorem fourth_table_witness (h : FourthRange p s l b N n) :
    fourthTableLow p s l b N n ≤ intervalMaximumSize N n ∧
    fourthTableHigh p s l b N n ≤ intervalMaximumSize (n - N - 1) n := by
  have hn := h.hn
  have left (hs : s ≤ l) := fourth_plateau_lower h.hd.1 hn h.lower (h.plateau hs)
  have right (hs : b ≤ s) := fourth_active_lower h.hd.1 (by omega) (h.active hs) h.upper
  have middle (hl : l < s) (hu : s < b) := fourth_local_prime_lower h hl.le hu.le
    (fun hp => by obtain ⟨he, he', _⟩ := h.join hp; linarith)
  constructor
  · unfold fourthTableLow
    split_ifs with hb hl
    · exact (right hb).1
    · exact (left hl).1
    · exact (middle (lt_of_not_ge hl) (lt_of_not_ge hb)).1
  · unfold fourthTableHigh
    split_ifs with hl hb
    · exact (left hl).2
    · exact (right hb).2
    · exact (middle (lt_of_not_ge hl) (lt_of_not_ge hb)).2

private theorem fourth_dense_mono {A C : Finset ℕ} (hCA : C ⊆ A)
    (h : FourthDense p s l b N n C) : FourthDense p s l b N n A := by
  have hle (X : Finset ℕ) : (X \ A).card ≤ (X \ C).card :=
    card_le_card (sdiff_subset_sdiff (Subset.refl _) hCA)
  rcases h with ⟨hl, h⟩ | ⟨ht, hl, h⟩ | ⟨hb, h⟩ | ⟨hl, hb, hp, h⟩ |
      ⟨hp, hs, h⟩ | ⟨hp, hs, h₉, hh, u, hu, hc⟩
  · exact Or.inl ⟨hl, (Nat.mul_le_mul_left _ (hle _)).trans h⟩
  · exact Or.inr (Or.inl ⟨ht, hl, (Nat.mul_le_mul_left _ (hle _)).trans h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hb, (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, hb, hp, (Nat.mul_le_mul_left _ (hle _)).trans h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hs, (Nat.mul_le_mul_left _ (hle _)).trans h⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, hs, h₉, ?_, u, hu, ?_⟩))))
    · exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle _))).trans hh
    · exact hc.trans (card_le_card (filter_subset_filter _ hCA))

theorem fourth_table_finite_low (h : FourthRange p s l b N n)
    (hN : s = 7 / 30 → N = 7 * n / 30)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → FourthNeed p s l b N n A → FourthDense p s l b N n A) :
    intervalMaximumSize N n = fourthTableLow p s l b N n := by
  have hn := h.hn
  have hw := (fourth_table_witness h).1
  refine le_antisymm ?_ hw
  obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider N n (by omega)
  have hd := hc A hA ha (fourth_need_of_table h (Or.inl (hw.trans_eq he.symm)))
  rw [← he]
  have hj (hp : p = 9) (hs : s = 7 / 30) :
      n / 30 + 2 + triangularInverse (n - 4 * N + 5) ≤ fourthTableLow p s l b N n := by
    obtain ⟨_, hb, hv⟩ := h.join hp
    rw [fourthTableLow, ite_eq_left (show b ≤ s by rw [hs, hb])]
    have := hN hs
    omega
  rcases hd with ⟨hl, hh⟩ | ⟨ht, hl, hh⟩ | ⟨hb, hh⟩ | ⟨hl, hb, hp, hh⟩ |
      ⟨hp, hs, hh⟩ | ⟨hp, hs, hh⟩
  · exact (fourth_plateau_low h.hd.1 hn h.lower (h.plateau hl) hA ha hh).trans (h.low_plateau hl)
  · exact (fourth_local_two_low h.hd.1 hn (h.two ht hl) hA ha hh).trans (h.low_plateau hl)
  · rw [fourthTableLow, ite_eq_left hb]
    exact fourth_active_upper h.hd.1 (by omega) (h.active hb) h.upper hA ha hh
  · exact (fourth_local_prime_low h hl hb hp hA ha hh).trans (fourth_table_prime_ties h hl hb hp).1
  · exact (fourth_local_odd_low (h.join hp).2.2 hn (hN hs) hA ha hh).trans (hj hp hs)
  · exact (fourth_local_nine_low (h.join hp).2.2 hn (hN hs) hA ha hh).trans (hj hp hs)

theorem fourth_table_finite_high (h : FourthRange p s l b N n)
    (hN : s = 7 / 30 → N = 7 * n / 30 - 1)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → FourthNeed p s l b N n A → FourthDense p s l b N n A) :
    intervalMaximumSize (n - N - 1) n = fourthTableHigh p s l b N n := by
  have hn := h.hn
  have hw := (fourth_table_witness h).2
  refine le_antisymm ?_ hw
  obtain ⟨A, hA, ha, he⟩ := exists_intervalMaximumSize_avoider (n - N - 1) n (by omega)
  have hpair := outer_pairs (N := N) (by have := h.upper; omega) hA ha
  have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
  have hd := fourth_dense_mono inter_subset_left
    (hc _ inter_subset_right hav (fourth_need_of_table h (Or.inr (by omega))))
  rw [← he]
  have hj (hp : p = 9) (hs : s = 7 / 30) : s ≤ l := by rw [hs, (h.join hp).1]
  rcases hd with ⟨hl, hh⟩ | ⟨ht, hl, hh⟩ | ⟨hb, hh⟩ | ⟨hl, hb, hp, hh⟩ |
      ⟨hp, hs, hh⟩ | ⟨hp, hs, hh⟩
  · rw [fourthTableHigh, ite_eq_left hl]
    exact fourth_plateau_high h.hd.1 hn h.lower (h.plateau hl) hA ha hh
  · rw [fourthTableHigh, ite_eq_left hl]
    exact fourth_local_two_high h.hd.1 hn (h.two ht hl) hA ha hh
  · exact (fourth_active_upper_high h.hd.1 (by omega) (h.active hb) h.upper hA ha hh).trans
      (h.high_active hb)
  · exact (fourth_local_prime_high h hl hb hp hA ha hh).trans (fourth_table_prime_ties h hl hb hp).2
  · rw [fourthTableHigh, ite_eq_left (hj hp hs)]
    exact fourth_local_odd_high (h.join hp).2.2 hn (hN hs) hA ha hh
  · rw [fourthTableHigh, ite_eq_left (hj hp hs)]
    exact fourth_local_nine_high (h.join hp).2.2 hn (hN hs) hA ha hh

end Erdos361.Reciprocal
