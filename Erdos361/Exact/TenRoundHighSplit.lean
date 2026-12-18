module

public import Erdos361.Exact.TenRoundHighCharge
import Erdos361.Exact.OuterPairs

/-!
# The complementary pair count at seven tenths

Write n = 10V = 11U + r and t = V - U. The prefix ends at 3V - 1,
just before the first complementary pair. A term on the third
band past the prefix uses a pair slot. Empty pairs in the last
three bands also use up capacity.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {U V t r D : ℕ}

/-- Every prefix member belongs to one of the seven pieces. Include
the tail of the third band on both sides to count its size exactly. -/
private theorem ten_round_high_prefix (hn : 10 * V = 11 * U + r)
    (hr : r ≤ 10) (hw : U + t = V) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    (A ∩ Icc 1 (3 * V - 1)).card + (A ∩ Icc (3 * V) (3 * V + D)).card ≤
      (A ∩ Icc 1 D).card +
      (tenRoundHighLo A U t D 1).card + (tenRoundHighLo A U t D 2).card +
      (tenRoundHighLo A U t D 3).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card + (tenRoundHighHi A U V t D 3).card := by
  have hd : Disjoint (A ∩ Icc 1 (3 * V - 1)) (A ∩ Icc (3 * V) (3 * V + D)) := by
    rw [disjoint_left]
    intro x hx hy
    have h₁ := mem_Icc.mp (mem_inter.mp hx).2
    have h₂ := mem_Icc.mp (mem_inter.mp hy).2
    omega
  have hsub : (A ∩ Icc 1 (3 * V - 1)) ∪ (A ∩ Icc (3 * V) (3 * V + D)) ⊆
      (A ∩ Icc 1 D) ∪ tenRoundHighLo A U t D 1 ∪ tenRoundHighLo A U t D 2 ∪
      tenRoundHighLo A U t D 3 ∪ tenRoundHighHi A U V t D 1 ∪
      tenRoundHighHi A U V t D 2 ∪ tenRoundHighHi A U V t D 3 := by
    intro x hx
    simp only [mem_union, mem_inter, mem_Icc] at hx
    have hxA := hx.elim And.left And.left
    have := ten_round_local_half hn ha hD hH hxA (by omega)
    simp only [tenRoundHighLo, tenRoundHighHi, mem_union, mem_inter, hxA, true_and,
      mem_Icc, mem_Ioc]
    omega
  rw [← card_union_of_disjoint hd]
  refine (card_le_card hsub).trans ?_
  iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact le_rfl

/-- Two separated intervals of empty pairs use distinct slots. -/
private theorem ten_round_high_empty_add {a b c d : ℕ} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) :
    tenRoundHighEmpty A V a b + tenRoundHighEmpty A V c d ≤ tenRoundHighEmpty A V a d := by
  unfold tenRoundHighEmpty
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
private theorem ten_round_high_empty_total (hn : 10 * V = 11 * U + r)
    (hr : r ≤ 10) (hw : U + t = V) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) :
    tenRoundHighEmpty A V (3 * V) (3 * V + 10 * D) +
      tenRoundHighEmpty A V (4 * U - 10 * D) (4 * U + t / 2) +
      tenRoundHighEmpty A V (4 * U + t / 2 + 1) (4 * V + 10 * D) +
      tenRoundHighEmpty A V (5 * U - 10 * D) (5 * U + t / 2) ≤
      tenRoundHighEmpty A V (3 * V) (5 * V) := by
  have h₁ := ten_round_high_empty_add (A := A) (V := V)
    (a := 3 * V) (b := 3 * V + 10 * D) (c := 4 * U - 10 * D) (d := 4 * U + t / 2)
    (by omega) (by omega) (by omega)
  have h₂ := ten_round_high_empty_add (A := A) (V := V)
    (a := 3 * V) (b := 4 * U + t / 2) (c := 4 * U + t / 2 + 1) (d := 4 * V + 10 * D)
    (by omega) (by omega) (by omega)
  have h₃ := ten_round_high_empty_add (A := A) (V := V)
    (a := 3 * V) (b := 4 * V + 10 * D) (c := 5 * U - 10 * D) (d := 5 * U + t / 2)
    (by omega) (by omega) (by omega)
  have h₄ := ten_round_high_empty_add (A := A) (V := V)
    (a := 3 * V) (b := 5 * U + t / 2) (c := 5 * V) (d := 5 * V)
    (by omega) (by omega) (by omega)
  omega

private theorem ten_round_high_pairs (hV : 0 < V) (hA : A ⊆ Icc 1 (7 * V))
    (ha : Avoids A (10 * V)) :
    A.card + tenRoundHighEmpty A V (3 * V) (5 * V) ≤
      (A ∩ Icc 1 (3 * V - 1)).card + (2 * V + 1) := by
  have h := outer_pairs (N := 3 * V - 1) (by omega)
    (show A ⊆ Icc 1 (10 * V - (3 * V - 1) - 1) by
      rwa [show 10 * V - (3 * V - 1) - 1 = 7 * V by omega]) ha
  rw [show 10 * V / 2 = 5 * V by omega,
    show 5 * V - (3 * V - 1) = 2 * V + 1 by omega,
    show Ioc (3 * V - 1) (5 * V) = Icc (3 * V) (5 * V) by
      ext x
      rw [mem_Ioc, mem_Icc]
      omega] at h
  exact h

private theorem ten_round_high_lo_cap (j : ℕ) :
    (tenRoundHighLo A U t D j).card ≤ t / 2 + D + 1 := by
  have h := card_le_card (show tenRoundHighLo A U t D j ⊆
    Icc (j * U - D) (j * U + t / 2) from inter_subset_right)
  rw [Nat.card_Icc] at h
  omega

private theorem ten_round_high_hi_cap (hw : U + t = V) (j : ℕ) (hj : 1 ≤ j) :
    (tenRoundHighHi A U V t D j).card + t / 2 ≤ j * t + D := by
  have h := card_le_card (show tenRoundHighHi A U V t D j ⊆
    Ioc (j * U + t / 2) (j * V + D) from inter_subset_right)
  rw [Nat.card_Ioc] at h
  have hmul : j * V = j * U + j * t := by rw [← hw, Nat.mul_add]
  have hpos : t ≤ j * t := Nat.le_mul_of_pos_left _ hj
  omega

/-- The first three bands and the low terms must already cover at
least 6t - 5 sites, so each piece is large and few pairs are empty. -/
private theorem ten_round_high_room (hn : 10 * V = 11 * U + r)
    (hr : r ≤ 10) (hw : U + t = V) (hA : A ⊆ Icc 1 (7 * V)) (ha : Avoids A (10 * V))
    (hsize : 2 * V + 6 * t ≤ A.card + 4) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    tenRoundHighEmpty A V (3 * V) (5 * V) ≤ 8 * D ∧
    (∀ j ∈ Icc 1 3, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 3, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) := by
  have hp := ten_round_high_pairs (by omega) hA ha
  have hq := ten_round_high_prefix hn hr hw ha hD ht hH
  have he := card_le_card (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  rw [Nat.card_Icc] at he
  have hx := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 1
  have hy := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 2
  have hz := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 3
  have h₁ := ten_round_high_hi_cap (A := A) (D := D) hw 1 (by decide)
  have hs := ten_round_high_hi_cap (A := A) (D := D) hw 2 (by decide)
  have hu := ten_round_high_hi_cap (A := A) (D := D) hw 3 (by decide)
  refine ⟨by omega, ?_, ?_⟩
  all_goals
    intro j hj
    have := mem_Icc.mp hj
    rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl <;> omega

/-- Sums from the first band fill the lower parts of bands four
and five except for the initial margin and empty pairs. -/
private theorem ten_round_high_late_lo (hn : 10 * V = 11 * U + r)
    (hr : r ≤ 10) (hw : U + t = V) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (he : tenRoundHighEmpty A V (3 * V) (5 * V) ≤ 8 * D)
    {j : ℕ} (hj : 4 ≤ j) (hj' : j ≤ 5) :
    t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D := by
  have hj45 : j = 4 ∨ j = 5 := by omega
  have h := ten_round_high_charge (l := j * U + D) (u := j * U + t / 2)
    (X := tenRoundHighLo A U t D j) (L := 3 * V) (R := 5 * V) ha
    (by rcases hj45 with rfl | rfl <;> omega) (by
      intro y hy
      have := mem_Icc.mp hy
      exact ten_round_high_dense hw hD ht hH (by omega) hj' this.1
        (by rcases hj45 with rfl | rfl <;> omega)) (by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Icc.mp hyI
      exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩)
    (by rcases hj45 with rfl | rfl <;> omega) (by rcases hj45 with rfl | rfl <;> omega)
  omega

/-- The same interior filling applies above the split in band four. -/
private theorem ten_round_high_late_hi (hn : 10 * V = 11 * U + r)
    (hr : r ≤ 10) (hw : U + t = V) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (he : tenRoundHighEmpty A V (3 * V) (5 * V) ≤ 8 * D) :
    4 * t ≤ (tenRoundHighHi A U V t D 4).card + t / 2 + 20 * D := by
  have h := ten_round_high_charge (l := 4 * U + t / 2 + 1) (u := 4 * V - D)
    (X := tenRoundHighHi A U V t D 4) (L := 3 * V) (R := 5 * V) ha (by omega) (by
      intro y hy
      have := mem_Icc.mp hy
      exact ten_round_high_dense (j := 4) hw hD ht hH (by decide) (by decide)
        (by omega) (by omega)) (by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Icc.mp hyI
      exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr (by omega)⟩) (by omega) (by omega)
  omega

/-- Every piece needed for the rank constraints is large. The
complementary count subtracts exactly the charged sites from the
capacity of the prefix and its pairs. -/
theorem ten_round_high_split (hn : 10 * V = 11 * U + r)
    (hr : r ≤ 10) (hw : U + t = V) (hA : A ⊆ Icc 1 (7 * V)) (ha : Avoids A (10 * V))
    (hsize : 2 * V + 6 * t ≤ A.card + 4) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    (∀ j ∈ Icc 1 5, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 4, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) ∧
    A.card + tenRoundHighG A V D +
      tenRoundHighEmpty A V (4 * U - 10 * D) (4 * U + t / 2) +
      tenRoundHighEmpty A V (4 * U + t / 2 + 1) (4 * V + 10 * D) +
      tenRoundHighEmpty A V (5 * U - 10 * D) (5 * U + t / 2) ≤
      2 * V + 1 + (A ∩ Icc 1 D).card +
      (tenRoundHighLo A U t D 1).card + (tenRoundHighLo A U t D 2).card +
      (tenRoundHighLo A U t D 3).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card + (tenRoundHighHi A U V t D 3).card := by
  obtain ⟨he, hl, hu⟩ := ten_round_high_room hn hr hw hA ha hsize hD ht hH
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have := mem_Icc.mp hj
    rcases le_or_gt j 3 with h | h
    · exact hl j (mem_Icc.mpr ⟨this.1, h⟩)
    · exact ten_round_high_late_lo hn hr hw ha hD ht hH he h this.2
  · intro j hj
    have := mem_Icc.mp hj
    rcases le_or_gt j 3 with h | h
    · exact hu j (mem_Icc.mpr ⟨this.1, h⟩)
    · rw [show j = 4 by omega]
      exact ten_round_high_late_hi hn hr hw ha hD ht hH he
  · have hp := ten_round_high_pairs (by omega) hA ha
    have hq := ten_round_high_prefix hn hr hw ha hD ht hH
    have ht' := ten_round_high_empty_total (A := A) hn hr hw hD ht
    unfold tenRoundHighG
    omega

end Erdos361.Reciprocal
