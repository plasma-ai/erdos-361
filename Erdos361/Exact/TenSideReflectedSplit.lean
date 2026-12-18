module

public import Erdos361.Exact.TenHighDefs
import all Erdos361.Exact.TenHighSplit
import Erdos361.Exact.OuterPairs

/-!
# Splitting the reflected count below seven tenths

The prefix can extend past 33t but stops before the next band.
Start the complementary pairs immediately after the prefix.
Only the fourth and fifth bands need charges for empty pairs.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {t N D : ℕ}

/-- No term beyond the margin of band three can enter the prefix. -/
private theorem ten_side_pairs (hA : A ⊆ Icc 1 (110 * t - N - 1)) (ha : Avoids A (110 * t))
    (hN : N ≤ 34 * t) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    A.card + N + tenHighEmpty A t (N + 1) (55 * t) ≤
      55 * t + (A ∩ Icc 1 D).card +
      (tenHighLo A t D 1).card + (tenHighLo A t D 2).card + (tenHighLo A t D 3).card +
      (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + (tenHighHi A t D 3).card := by
  have h := outer_pairs (by omega) hA ha
  rw [show 110 * t / 2 = 55 * t by omega, show Ioc N (55 * t) = Icc (N + 1) (55 * t) by
    ext x
    rw [mem_Ioc, mem_Icc]
    omega] at h
  have hsub : A ∩ Icc 1 N ⊆ (A ∩ Icc 1 (33 * t - 1)) ∪ (A ∩ Icc (33 * t) (33 * t + D)) := by
    intro x hx
    obtain ⟨hxA, hxN⟩ := mem_inter.mp hx
    have := mem_Icc.mp hxN
    have := ten_local_half ha hD hH hxA (by omega)
    simp only [mem_union, mem_inter, mem_Icc, hxA, true_and]
    omega
  have hp := (card_le_card hsub).trans (card_union_le _ _)
  have hq := ten_high_prefix ha hD ht hH
  unfold tenHighEmpty
  omega

/-- The charges at bands four and five count disjoint empty pairs. -/
private theorem ten_side_empty (hN : N ≤ 34 * t) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) :
    tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2) +
      tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) +
      tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2) ≤
      tenHighEmpty A t (N + 1) (55 * t) := by
  have h₁ := ten_high_empty_add (A := A) (t := t)
    (a := N + 1) (b := N + 1) (c := 40 * t - 10 * D) (d := 40 * t + t / 2)
    (by omega) (by omega) (by omega)
  have h₂ := ten_high_empty_add (A := A) (t := t)
    (a := N + 1) (b := 40 * t + t / 2) (c := 40 * t + t / 2 + 1) (d := 44 * t + 10 * D)
    (by omega) (by omega) (by omega)
  have h₃ := ten_high_empty_add (A := A) (t := t)
    (a := N + 1) (b := 44 * t + 10 * D) (c := 50 * t - 10 * D) (d := 50 * t + t / 2)
    (by omega) (by omega) (by omega)
  have h₄ := ten_high_empty_add (A := A) (t := t)
    (a := N + 1) (b := 50 * t + t / 2) (c := 55 * t) (d := 55 * t)
    (by omega) (by omega) (by omega)
  omega

/-- The first three bands and the low terms must already cover at
least 6t sites, so each piece is large and few pairs are empty. -/
private theorem ten_side_room (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t)) (hsize : 61 * t ≤ A.card + N) (hN : N ≤ 34 * t)
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    tenHighEmpty A t (N + 1) (55 * t) ≤ 8 * D ∧
    (∀ j ∈ Icc 1 3, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 3, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) := by
  have hp := ten_side_pairs hA ha hN hD ht hH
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
private theorem ten_side_late_lo (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hN : N ≤ 34 * t) (he : tenHighEmpty A t (N + 1) (55 * t) ≤ 8 * D)
    {j : ℕ} (hj : 4 ≤ j) (hj' : j ≤ 5) :
    t / 2 ≤ (tenHighLo A t D j).card + 20 * D := by
  have hj45 : j = 4 ∨ j = 5 := by omega
  have h := ten_high_charge (l := 10 * j * t + D) (u := 10 * j * t + t / 2)
    (X := tenHighLo A t D j) (L := N + 1) (U := 55 * t) ha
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
private theorem ten_side_late_hi (ha : Avoids A (110 * t)) (hD : 1200 ≤ D)
    (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hN : N ≤ 34 * t) (he : tenHighEmpty A t (N + 1) (55 * t) ≤ 8 * D) :
    4 * t ≤ (tenHighHi A t D 4).card + t / 2 + 20 * D := by
  have h := ten_high_charge (l := 40 * t + t / 2 + 1) (u := 44 * t - D)
    (X := tenHighHi A t D 4) (L := N + 1) (U := 55 * t) ha (by omega) (by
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
theorem ten_side_split (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t)) (hsize : 61 * t ≤ A.card + N) (hN : N ≤ 34 * t)
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    (∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) ∧
    A.card + N +
      tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2) +
      tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) +
      tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2) ≤
      55 * t + (A ∩ Icc 1 D).card +
      (tenHighLo A t D 1).card + (tenHighLo A t D 2).card + (tenHighLo A t D 3).card +
      (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + (tenHighHi A t D 3).card := by
  obtain ⟨he, hl, hu⟩ := ten_side_room hA ha hsize hN hD ht hH
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have := mem_Icc.mp hj
    rcases le_or_gt j 3 with h | h
    · exact hl j (mem_Icc.mpr ⟨this.1, h⟩)
    · exact ten_side_late_lo ha hD ht hH hN he h this.2
  · intro j hj
    have := mem_Icc.mp hj
    rcases le_or_gt j 3 with h | h
    · exact hu j (mem_Icc.mpr ⟨this.1, h⟩)
    · rw [show j = 4 by omega]
      exact ten_side_late_hi ha hD ht hH hN he
  · have hp := ten_side_pairs hA ha hN hD ht hH
    have ht' := ten_side_empty (A := A) hN hD ht
    omega

end Erdos361.Reciprocal
