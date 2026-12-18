module

public import Erdos361.Exact.FourthLocalTwoCharge
import Erdos361.Exact.FourthLocalTwoLocal
import all Erdos361.Exact.TenRoundHighSplit
import Erdos361.Exact.OuterPairs

/-!
# Complementary pairs above the two order-nine bands

The five pieces of the prefix pay for empty pairs above the cutoff.
Dense sums of the first band then fill both sides of bands three and
four, apart from the margins and the empty pairs.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {U V t r N D : ℕ}

/-- Count the prefix and all the empty pairs, including the midpoint. -/
private theorem fourth_local_two_count (hn : 10 * U = 9 * V + 3 * r)
    (hr : r ≤ 2) (hu : 100 * N ≤ 25 * (10 * U)) (hU : 0 < U)
    (hA : A ⊆ Icc 1 (10 * U - N - 1)) (ha : Avoids A (10 * U))
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card + N + tenRoundHighEmpty A U (N + 1) (5 * U) ≤
      5 * U + (A ∩ Icc 1 D).card + (tenRoundHighLo A U t D 1).card +
      (tenRoundHighLo A U t D 2).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card := by
  have hsub : A ∩ Icc 1 N ⊆ (A ∩ Icc 1 D) ∪
      tenRoundHighLo A U t D 1 ∪ tenRoundHighLo A U t D 2 ∪
      tenRoundHighHi A U V t D 1 ∪ tenRoundHighHi A U V t D 2 := by
    intro x hx
    obtain ⟨hxA, hxI⟩ := mem_inter.mp hx
    rw [mem_Icc] at hxI
    have := fourth_local_two_local hn hr hD hH ha hxA (by omega)
    simp only [tenRoundHighLo, tenRoundHighHi, mem_union, mem_inter, hxA, true_and,
      mem_Icc, mem_Ioc]
    omega
  have hq : (A ∩ Icc 1 N).card ≤
      (A ∩ Icc 1 D).card + (tenRoundHighLo A U t D 1).card +
      (tenRoundHighLo A U t D 2).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card := by
    refine (card_le_card hsub).trans ?_
    iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hp := outer_pairs (N := N) (by omega) hA ha
  rw [show 10 * U / 2 = 5 * U by omega,
    show Ioc N (5 * U) = Icc (N + 1) (5 * U) by
      ext x
      rw [mem_Ioc, mem_Icc]
      omega] at hp
  unfold tenRoundHighEmpty
  omega

/-- The four charged intervals are disjoint above the prefix. -/
private theorem fourth_local_two_empty_total (hn : 10 * U = 9 * V + 3 * r)
    (hw : U + t = V) (hu : 100 * N ≤ 25 * (10 * U))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) :
    fourthTwoH A U t D 3 + fourthTwoK A U V t D 3 +
      fourthTwoH A U t D 4 + fourthTwoK A U V t D 4 ≤
      tenRoundHighEmpty A U (N + 1) (5 * U) := by
  have h₁ := ten_round_high_empty_add (A := A) (V := U)
    (a := N + 1) (b := N + 1) (c := 3 * U - 10 * D) (d := 3 * U + t / 2)
    le_rfl (by omega) (by omega)
  have h₂ := ten_round_high_empty_add (A := A) (V := U)
    (a := N + 1) (b := 3 * U + t / 2) (c := 3 * U + t / 2 + 1) (d := 3 * V + 10 * D)
    (by omega) (by omega) (by omega)
  have h₃ := ten_round_high_empty_add (A := A) (V := U)
    (a := N + 1) (b := 3 * V + 10 * D) (c := 4 * U - 20 * D) (d := 4 * U + t / 2)
    (by omega) (by omega) (by omega)
  have h₄ := ten_round_high_empty_add (A := A) (V := U)
    (a := N + 1) (b := 4 * U + t / 2) (c := 4 * U + t / 2 + 1) (d := 4 * V + 20 * D)
    (by omega) (by omega) (by omega)
  have h₅ := ten_round_high_empty_add (A := A) (V := U)
    (a := N + 1) (b := 4 * V + 20 * D) (c := 5 * U) (d := 5 * U)
    (by omega) (by omega) le_rfl
  change tenRoundHighEmpty A U (3 * U - 10 * D) (3 * U + t / 2) +
    tenRoundHighEmpty A U (3 * U + t / 2 + 1) (3 * V + 10 * D) +
    tenRoundHighEmpty A U (4 * U - 20 * D) (4 * U + t / 2) +
    tenRoundHighEmpty A U (4 * U + t / 2 + 1) (4 * V + 20 * D) ≤ _
  omega

/-- Interior sites in the two later bands are subset sums. Each is
selected or uses an empty pair above the prefix. -/
private theorem fourth_local_two_later (hn : 10 * U = 9 * V + 3 * r)
    (hw : U + t = V) (hu : 100 * N ≤ 25 * (10 * U)) (ha : Avoids A (10 * U))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (he : tenRoundHighEmpty A U (N + 1) (5 * U) ≤ 8 * D)
    (j W : ℕ) (hj : 3 ≤ j) (hk : j ≤ 4) :
    t / 2 ≤ (tenRoundHighLo A U t W j).card + 20 * D ∧
    j * t ≤ (tenRoundHighHi A U V t W j).card + t / 2 + 20 * D := by
  have h₁ := Nat.mul_le_mul_right U hj
  have h₂ := Nat.mul_le_mul_right V hk
  have h₃ := Nat.mul_le_mul_right t hj
  have hmul : j * V = j * U + j * t := by rw [← hw, Nat.mul_add]
  constructor
  · have h := ten_round_high_charge (l := j * U + D) (u := j * U + t / 2)
      (X := tenRoundHighLo A U t W j) (L := N + 1) (R := 5 * U)
      ha (by omega) (by
        intro y hy
        have := mem_Icc.mp hy
        exact fourth_local_two_dense hn hD hH (j := j) (by omega) hk (by omega) (by omega)) (by
        intro y hy
        obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
        have := mem_Icc.mp hyI
        exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩) (by omega) (by omega)
    omega
  · have h := ten_round_high_charge (l := j * U + t / 2 + 1) (u := j * V - D)
      (X := tenRoundHighHi A U V t W j) (L := N + 1) (R := 5 * U)
      ha (by omega) (by
        intro y hy
        have := mem_Icc.mp hy
        exact fourth_local_two_dense hn hD hH (j := j) (by omega) hk (by omega) (by omega)) (by
        intro y hy
        obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
        have := mem_Icc.mp hyI
        exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr (by omega)⟩) (by omega) (by omega)
    omega

/-- Every side has room for the rank bounds. Retain all four empty
pair counts for the final complementary count. -/
theorem fourth_local_two_split (hn : 10 * U = 9 * V + 3 * r)
    (hr : r ≤ 2) (hw : U + t = V) (hu : 100 * N ≤ 25 * (10 * U))
    (hA : A ⊆ Icc 1 (10 * U - N - 1)) (ha : Avoids A (10 * U))
    (hsize : 5 * U + 3 * t ≤ A.card + N) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    (∀ j ∈ Icc 1 2, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) ∧
    t / 2 ≤ (tenRoundHighLo A U t (10 * D) 3).card + 20 * D ∧
    3 * t ≤ (tenRoundHighHi A U V t (10 * D) 3).card + t / 2 + 20 * D ∧
    t / 2 ≤ (tenRoundHighLo A U t (20 * D) 4).card + 20 * D ∧
    4 * t ≤ (tenRoundHighHi A U V t (20 * D) 4).card + t / 2 + 20 * D ∧
    A.card + N + fourthTwoH A U t D 3 + fourthTwoK A U V t D 3 +
      fourthTwoH A U t D 4 + fourthTwoK A U V t D 4 ≤
      5 * U + (A ∩ Icc 1 D).card + (tenRoundHighLo A U t D 1).card +
      (tenRoundHighLo A U t D 2).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card := by
  have hc := fourth_local_two_count (t := t) hn hr hu (by omega) hA ha hD hH
  have he := card_le_card (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  rw [Nat.card_Icc] at he
  have hx := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 1
  have hy := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 2
  have h₁ := ten_round_high_hi_cap (A := A) (D := D) hw 1 (by decide)
  have h₂ := ten_round_high_hi_cap (A := A) (D := D) hw 2 (by decide)
  have hempty : tenRoundHighEmpty A U (N + 1) (5 * U) ≤ 8 * D := by omega
  obtain ⟨h₃, h₄⟩ := fourth_local_two_later hn hw hu ha hD ht hH hempty 3 (10 * D)
    (by decide) (by decide)
  obtain ⟨h₅, h₆⟩ := fourth_local_two_later hn hw hu ha hD ht hH hempty 4 (20 * D)
    (by decide) (by decide)
  have hq := fourth_local_two_empty_total (A := A) hn hw hu hD ht
  refine ⟨?_, ?_, h₃, h₄, h₅, h₆, by omega⟩
  all_goals
    intro j hj
    have := mem_Icc.mp hj
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> omega

end Erdos361.Reciprocal
