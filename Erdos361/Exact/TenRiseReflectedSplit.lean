module

public import Erdos361.Exact.TenHighDefs
import all Erdos361.Exact.TenHighSplit
import all Erdos361.Exact.FinalNineShape

/-!
# Complementary pairs above seven tenths

Counting the pairs through seven tenths leaves the terms above
that cutoff unpaired. Their complements are within D of 33t by
three-term completion from the first band. Thus the same bounds
for the sizes of all the pieces still hold.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {t D N : ℕ}

/-- Count the terms above 77t separately from the paired slots. -/
private theorem ten_rise_pairs (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t)) (hN : 32 * t ≤ N) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    (A \ Icc 1 (77 * t)).card + 8 ≤ D ∧
    A.card + tenHighEmpty A t (33 * t) (55 * t) ≤
      (A ∩ Icc 1 (33 * t - 1)).card + (22 * t + 1) + (A \ Icc 1 (77 * t)).card := by
  let C := A ∩ Icc 1 (77 * t)
  have hc : Avoids C (110 * t) := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hp := ten_high_pairs (A := C) inter_subset_right hc hD ht
  have hsub : A \ Icc 1 (77 * t) ⊆ Ioc (77 * t) (77 * t + D - 8) := by
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_sdiff.mp hx
    have := mem_Icc.mp (hA hxA)
    rw [mem_Icc] at hxC
    refine mem_Ioc.mpr ⟨by omega, ?_⟩
    by_contra! h
    exact final_nine_gap ha hD hH hxA (by omega) (k := 3) (by decide) (by decide)
      (by omega) (by omega)
  have he : tenHighEmpty A t (33 * t) (55 * t) ≤ tenHighEmpty C t (33 * t) (55 * t) := by
    apply card_le_card
    intro y hy
    obtain ⟨hy, hl, hu⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, fun h => hl (mem_inter.mp h).1, fun h => hu (mem_inter.mp h).1⟩
  have hcard : (A \ Icc 1 (77 * t)).card + C.card = A.card := card_sdiff_add_card_inter _ _
  have hprefix : (C ∩ Icc 1 (33 * t - 1)).card ≤ (A ∩ Icc 1 (33 * t - 1)).card :=
    card_le_card (inter_subset_inter inter_subset_left (Subset.refl _))
  have := card_le_card hsub
  rw [Nat.card_Ioc] at this
  omega

/-- The first three bands and the low terms must already cover at
least 6t - D sites, so each piece is large and few pairs are empty. -/
private theorem ten_rise_room (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t))
    (hsize : 28 * t ≤ A.card) (hN : 32 * t ≤ N) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    tenHighEmpty A t (33 * t) (55 * t) ≤ 8 * D ∧
    (∀ j ∈ Icc 1 3, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 3, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) := by
  obtain ⟨hextra, hp⟩ := ten_rise_pairs hA ha hN hD ht hH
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

/-- Every piece needed for the rank constraints is large. The
complementary count subtracts exactly the charged sites from the
capacity of the prefix and its pairs. -/
theorem ten_rise_split (hA : A ⊆ Icc 1 (110 * t - N - 1))
    (ha : Avoids A (110 * t))
    (hsize : 28 * t ≤ A.card) (hN : 32 * t ≤ N) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    (∀ j ∈ Icc 1 5, t / 2 ≤ (tenHighLo A t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) ∧
    A.card + tenHighG A t D +
      tenHighEmpty A t (40 * t - 10 * D) (40 * t + t / 2) +
      tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D) +
      tenHighEmpty A t (50 * t - 10 * D) (50 * t + t / 2) ≤
      22 * t + 1 + (A \ Icc 1 (77 * t)).card + (A ∩ Icc 1 D).card +
      (tenHighLo A t D 1).card + (tenHighLo A t D 2).card + (tenHighLo A t D 3).card +
      (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + (tenHighHi A t D 3).card := by
  obtain ⟨he, hl, hu⟩ := ten_rise_room hA ha hsize hN hD ht hH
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
  · obtain ⟨_, hp⟩ := ten_rise_pairs hA ha hN hD ht hH
    have hq := ten_high_prefix ha hD ht hH
    have ht' := ten_high_empty_total (A := A) hD ht
    unfold tenHighG
    omega

end Erdos361.Reciprocal
