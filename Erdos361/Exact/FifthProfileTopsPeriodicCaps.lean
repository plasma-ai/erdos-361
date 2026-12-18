module

public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Mathlib.Tactic.Linarith

/-! # Sparse supports of orders eleven through thirteen at the fifth join -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {e : ℕ} {A : Finset (ZMod e)} {m : ZMod e → ℝ} {z : ℝ}

/-- A pair whose two available intervals have combined width at most the cutoff. -/
def FifthShortPair (A : Finset (ZMod e)) (i j : ZMod e) : Prop :=
  i + j ∉ A ∨ (i + i ∉ A ∧ j + j ∉ A)

/-- Masses and the least positive member are in units of 1/42. -/
structure FifthSparseCaps (A : Finset (ZMod e)) (m : ZMod e → ℝ) (z : ℝ) : Prop where
  lo : 0 ≤ z
  hi : z ≤ 5
  total : (e : ℝ) ≤ ∑ i ∈ A, m i
  one : ∀ i, m i ≤ 4 - z / 4
  pair : ∀ i ∈ A, ∀ j ∈ A, FifthShortPair A i j → m i + m j ≤ 4 + z / 2
  four : ∀ i j k v, FifthShortPair A i j → k + k ∉ A →
    m i + m j + m k + m v ≤ 76 / 7

/-- A nonzero label that pairs with every label would stabilize the
threefold sumset. Choose it with a present double when possible. -/
private theorem fifth_sparse_pair (hS : Support e 3 A) (hN : 3 ≤ A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ FifthShortPair A i j ∧
      (i + i ∈ A ∨ ∀ k ∈ A, k ≠ 0 → k + k ∉ A) := by
  classical
  by_cases h : ∃ i ∈ A, i ≠ 0 ∧ i + i ∈ A
  · obtain ⟨i, hi, hi0, hii⟩ := h
    obtain ⟨j, hj, hij⟩ : ∃ j ∈ A, i + j ∉ A := by
      by_contra! h
      apply hi0
      apply hS.aperiodic
      rintro _ ⟨w, hw, hmem, rfl⟩
      cases w with
      | nil => exact ⟨[i], by simp, by simp [hi], by simp⟩
      | cons x xs =>
        refine ⟨(i + x) :: xs, hw, ?_, by simp [add_assoc]⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h x (hmem x (by simp))
        · exact hmem y (List.mem_cons_of_mem _ hy)
    exact ⟨i, hi, j, hj, by rintro rfl; contradiction, Or.inl hij, Or.inl hii⟩
  push Not at h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
    (show 1 < (A.erase 0).card by have := Finset.card_erase_add_one hS.zero_mem; omega)
  obtain ⟨hi0, hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hj0, hj⟩ := Finset.mem_erase.mp hj
  exact ⟨i, hi, j, hj, hij, Or.inr ⟨h i hi hi0, h j hj hj0⟩, Or.inr h⟩

set_option maxHeartbeats 1300000 in
theorem fifth_sparse_caps_false (hS : Support e 3 A) (he : 11 ≤ e)
    (hn : A.card ≤ 4) (h4 : A.card = 4 → 13 ≤ e ∨ 2 ≤ (A.filter fun i => i + i ∉ A).card)
    (h : FifthSparseCaps A m z) : False := by
  classical
  let D (B : Finset (ZMod e)) := B.filter fun k => k + k ∉ A
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast he
  have hlo := h.lo
  have hhi := h.hi
  have htotal := h.total
  have hs (B : Finset (ZMod e)) : ∑ k ∈ B, m k ≤ B.card * (4 - z / 4) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := B) (fun k _ => h.one k))
  by_cases hsml : A.card ≤ 2
  · have h' : (A.card : ℝ) ≤ 2 := by exact_mod_cast hsml
    linarith only [htotal, he', hs A, hlo, mul_le_mul_of_nonneg_right h'
      (show 0 ≤ 4 - z / 4 by linarith)]
  obtain ⟨i, hi, j, hj, hij, hp, hrest⟩ := fifth_sparse_pair hS (by omega)
  let B := (A.erase i).erase j
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hB : B.card + 2 = A.card := by
    have := Finset.card_erase_add_one hi
    have := Finset.card_erase_add_one hj'
    dsimp [B]; omega
  have hBA : B ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hsum : (e : ℝ) ≤ m i + m j + ∑ k ∈ B, m k := by
    rw [add_assoc, Finset.add_sum_erase _ _ hj', Finset.add_sum_erase _ _ hi]
    exact htotal
  have hpair := h.pair i hi j hj hp
  have hsize := hs B
  have hD : (D A).card ≤ (D B).card + 1 ∨ B.card ≤ (D B).card + 1 := by
    rcases hrest with hii | hall
    · left
      refine (Finset.card_le_card (show D A ⊆ insert j (D B) from ?_)).trans
        (Finset.card_insert_le _ _)
      intro k hk
      obtain ⟨hk, hkk⟩ := Finset.mem_filter.mp hk
      by_cases hkj : k = j
      · exact Finset.mem_insert.mpr (Or.inl hkj)
      have hki : k ≠ i := by rintro rfl; contradiction
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, hk⟩⟩, hkk⟩)
    · right
      refine (Finset.card_le_card (show B ⊆ insert 0 (D B) from ?_)).trans
        (Finset.card_insert_le _ _)
      intro k hk
      by_cases hk0 : k = 0
      · exact Finset.mem_insert.mpr (Or.inl hk0)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, hall k (hBA hk) hk0⟩)
  rcases show A.card = 3 ∨ A.card = 4 by omega with hN | hN
  · rw [show B.card = 1 by omega] at hsize
    norm_num at hsize
    linarith only [he', hsize, hsum, hpair, hhi]
  · rcases h4 hN with h13 | hd
    · rw [show B.card = 2 by omega] at hsize
      norm_num at hsize
      linarith only [hsize, hsum, hpair, show (13 : ℝ) ≤ e by exact_mod_cast h13]
    · change 2 ≤ (D A).card at hd
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (D B).card by omega)
      obtain ⟨hk, hkk⟩ := Finset.mem_filter.mp hk
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
        (show (B.erase k).card = 1 by have := Finset.card_erase_add_one hk; omega)
      rw [← Finset.add_sum_erase _ _ hk, hv, Finset.sum_singleton] at hsum
      linarith only [he', hsum, h.four i j k v hp hkk]

end Erdos361.Reciprocal
