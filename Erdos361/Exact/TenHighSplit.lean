module

public import Erdos361.Exact.TenHighCharge
import Erdos361.Exact.OuterPairs

/-!
# The complementary pair count at seven tenths

Write n = 110t. The prefix ends at 33t - 1, just before the first
complementary pair. A term on the third band past the prefix uses a
pair slot. Empty pairs in the last three bands also use up capacity.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {t D : ℕ}

/-- Every prefix member belongs to one of the seven pieces. Include
the tail of the third band on both sides to count its size exactly. -/
private theorem ten_high_prefix (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    (A ∩ Icc 1 (33 * t - 1)).card + (A ∩ Icc (33 * t) (33 * t + D)).card ≤
      (A ∩ Icc 1 D).card +
      (tenHighLo A t D 1).card + (tenHighLo A t D 2).card + (tenHighLo A t D 3).card +
      (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + (tenHighHi A t D 3).card := by
  have hd : Disjoint (A ∩ Icc 1 (33 * t - 1)) (A ∩ Icc (33 * t) (33 * t + D)) := by
    rw [disjoint_left]
    intro x hx hy
    have h₁ := mem_Icc.mp (mem_inter.mp hx).2
    have h₂ := mem_Icc.mp (mem_inter.mp hy).2
    omega
  have hsub : (A ∩ Icc 1 (33 * t - 1)) ∪ (A ∩ Icc (33 * t) (33 * t + D)) ⊆
      (A ∩ Icc 1 D) ∪ tenHighLo A t D 1 ∪ tenHighLo A t D 2 ∪ tenHighLo A t D 3 ∪
      tenHighHi A t D 1 ∪ tenHighHi A t D 2 ∪ tenHighHi A t D 3 := by
    intro x hx
    simp only [mem_union, mem_inter, mem_Icc] at hx
    have hxA := hx.elim And.left And.left
    have := ten_local_half ha hD hH hxA (by omega)
    simp only [tenHighLo, tenHighHi, mem_union, mem_inter, hxA, true_and, mem_Icc, mem_Ioc]
    omega
  rw [← card_union_of_disjoint hd]
  refine (card_le_card hsub).trans ?_
  iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact le_rfl

/-- Two separated intervals of empty pairs use distinct slots. -/
private theorem ten_high_empty_add {a b c d : ℕ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    tenHighEmpty A t a b + tenHighEmpty A t c d ≤ tenHighEmpty A t a d := by
  unfold tenHighEmpty
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro x hx
    rcases mem_union.mp hx with h | h
    · have := mem_Icc.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), (mem_filter.mp h).2⟩
    · have := mem_Icc.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), (mem_filter.mp h).2⟩
  · rw [disjoint_left]
    intro x hx hy
    have := mem_Icc.mp (mem_filter.mp hx).1
    have := mem_Icc.mp (mem_filter.mp hy).1
    omega

/-- All four ranges of charged slots are disjoint. -/
private theorem ten_high_empty_total (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) :
    tenHighEmpty A t (33 * t) (33 * t + 10 * D) +
      tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2) +
      tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) +
      tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2) ≤
      tenHighEmpty A t (33 * t) (55 * t) := by
  have h₁ := ten_high_empty_add (A := A) (t := t)
    (a := 33 * t) (b := 33 * t + 10 * D) (c := 40 * t - 10 * D) (d := 40 * t + t / 2)
    (by omega) (by omega) (by omega)
  have h₂ := ten_high_empty_add (A := A) (t := t)
    (a := 33 * t) (b := 40 * t + t / 2) (c := 40 * t + t / 2 + 1) (d := 44 * t + 10 * D)
    (by omega) (by omega) (by omega)
  have h₃ := ten_high_empty_add (A := A) (t := t)
    (a := 33 * t) (b := 44 * t + 10 * D) (c := 50 * t - 10 * D) (d := 50 * t + t / 2)
    (by omega) (by omega) (by omega)
  have h₄ := ten_high_empty_add (A := A) (t := t)
    (a := 33 * t) (b := 50 * t + t / 2) (c := 55 * t) (d := 55 * t)
    (by omega) (by omega) (by omega)
  omega

private theorem ten_high_pairs (hA : A ⊆ Icc 1 (77 * t)) (ha : Avoids A (110 * t))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) :
    A.card + tenHighEmpty A t (33 * t) (55 * t) ≤
      (A ∩ Icc 1 (33 * t - 1)).card + (22 * t + 1) := by
  have h := outer_pairs (N := 33 * t - 1) (by omega)
    (show A ⊆ Icc 1 (110 * t - (33 * t - 1) - 1) by
      rwa [show 110 * t - (33 * t - 1) - 1 = 77 * t by omega]) ha
  rw [show 110 * t / 2 = 55 * t by omega,
    show 55 * t - (33 * t - 1) = 22 * t + 1 by omega,
    show Ioc (33 * t - 1) (55 * t) = Icc (33 * t) (55 * t) by
      ext x
      rw [mem_Ioc, mem_Icc]
      omega] at h
  exact h

private theorem ten_high_lo_cap (j : ℕ) :
    (tenHighLo A t D j).card ≤ t / 2 + D + 1 := by
  have h := card_le_card (show tenHighLo A t D j ⊆
    Icc (10 * j * t - D) (10 * j * t + t / 2) from inter_subset_right)
  rw [Nat.card_Icc] at h
  omega

private theorem ten_high_hi_cap (j : ℕ) (hj : 1 ≤ j) :
    (tenHighHi A t D j).card + t / 2 ≤ j * t + D := by
  have h := card_le_card (show tenHighHi A t D j ⊆
    Ioc (10 * j * t + t / 2) (11 * j * t + D) from inter_subset_right)
  rw [Nat.card_Ioc] at h
  have hmul : 11 * j * t = 10 * j * t + j * t := by
    rw [show 11 * j = 10 * j + j from Nat.succ_mul 10 j, Nat.add_mul]
  have hpos : t ≤ j * t := Nat.le_mul_of_pos_left _ hj
  omega

/-- The first three bands and the low terms must already cover at
least 6t - 1 sites, so each piece is large and few pairs are empty. -/
private theorem ten_high_room (hA : A ⊆ Icc 1 (77 * t)) (ha : Avoids A (110 * t))
    (hsize : 28 * t ≤ A.card) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    tenHighEmpty A t (33 * t) (55 * t) ≤ 8 * D ∧
    (∀ j ∈ Icc 1 3, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 3, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) := by
  have hp := ten_high_pairs hA ha hD ht
  have hq := ten_high_prefix ha hD ht hH
  have he := card_le_card (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  rw [Nat.card_Icc] at he
  have hx := ten_high_lo_cap (A := A) (t := t) (D := D) 1
  have hy := ten_high_lo_cap (A := A) (t := t) (D := D) 2
  have hz := ten_high_lo_cap (A := A) (t := t) (D := D) 3
  have hr := ten_high_hi_cap (A := A) (t := t) (D := D) 1 (by decide)
  have hs := ten_high_hi_cap (A := A) (t := t) (D := D) 2 (by decide)
  have hu := ten_high_hi_cap (A := A) (t := t) (D := D) 3 (by decide)
  refine ⟨by omega, ?_, ?_⟩
  all_goals
    intro j hj
    have := mem_Icc.mp hj
    rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl <;> omega

/-- Sums from the first band fill the lower parts of bands four
and five except for the initial margin and empty pairs. -/
private theorem ten_high_late_lo (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (he : tenHighEmpty A t (33 * t) (55 * t) ≤ 8 * D)
    {j : ℕ} (hj : 4 ≤ j) (hj' : j ≤ 5) :
    t / 2 ≤ (tenHighLo A t D j).card + 20 * D := by
  have hj45 : j = 4 ∨ j = 5 := by omega
  have h := ten_high_charge (l := 10 * j * t + D) (u := 10 * j * t + t / 2)
    (X := tenHighLo A t D j) (L := 33 * t) (U := 55 * t) ha
    (by rcases hj45 with rfl | rfl <;> omega) (by
      intro y hy
      have := mem_Icc.mp hy
      exact ten_high_dense hD ht hH (by omega) hj' this.1
        (by rcases hj45 with rfl | rfl <;> omega)) (by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Icc.mp hyI
      exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩)
    (by rcases hj45 with rfl | rfl <;> omega) (by rcases hj45 with rfl | rfl <;> omega)
  omega

/-- The same interior filling applies above the split in band four. -/
private theorem ten_high_late_hi (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (he : tenHighEmpty A t (33 * t) (55 * t) ≤ 8 * D) :
    4 * t ≤ (tenHighHi A t D 4).card + t / 2 + 20 * D := by
  have h := ten_high_charge (l := 40 * t + t / 2 + 1) (u := 44 * t - D)
    (X := tenHighHi A t D 4) (L := 33 * t) (U := 55 * t) ha (by omega) (by
      intro y hy
      have := mem_Icc.mp hy
      exact ten_high_dense (j := 4) hD ht hH (by decide) (by decide) (by omega) (by omega)) (by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Icc.mp hyI
      exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr (by omega)⟩) (by omega) (by omega)
  omega

/-- Every piece needed for the rank constraints is large. The
complementary count subtracts exactly the charged sites from the
capacity of the prefix and its pairs. -/
theorem ten_high_split (hA : A ⊆ Icc 1 (77 * t)) (ha : Avoids A (110 * t))
    (hsize : 28 * t ≤ A.card) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    (∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) ∧
    A.card + tenHighG A t D +
      tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2) +
      tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) +
      tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2) ≤
      22 * t + 1 + (A ∩ Icc 1 D).card +
      (tenHighLo A t D 1).card + (tenHighLo A t D 2).card + (tenHighLo A t D 3).card +
      (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + (tenHighHi A t D 3).card := by
  obtain ⟨he, hl, hu⟩ := ten_high_room hA ha hsize hD ht hH
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have := mem_Icc.mp hj
    rcases le_or_gt j 3 with h | h
    · exact hl j (mem_Icc.mpr ⟨this.1, h⟩)
    · exact ten_high_late_lo ha hD ht hH he h this.2
  · intro j hj
    have := mem_Icc.mp hj
    rcases le_or_gt j 3 with h | h
    · exact hu j (mem_Icc.mpr ⟨this.1, h⟩)
    · rw [show j = 4 by omega]
      exact ten_high_late_hi ha hD ht hH he
  · have hp := ten_high_pairs hA ha hD ht
    have hq := ten_high_prefix ha hD ht hH
    have ht' := ten_high_empty_total (A := A) hD ht
    unfold tenHighG
    omega

end Erdos361.Reciprocal
