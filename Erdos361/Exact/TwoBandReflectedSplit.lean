module

public import Erdos361.Exact.TwoBandReflectedCharge
import Erdos361.Exact.TwoBandLocal
import all Erdos361.Exact.TenRoundHighSplit
import Erdos361.Exact.OuterPairs

/-!
# Complementary pairs above two bands

Count the prefix and the part of band two extending past it together.
Every dense sum above the prefix uses a selected site or an empty pair.
After paying for the truncated part of band two, few pairs in band three
can be empty.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A : Finset ℕ} {U V t r N D : ℕ}

/-- The prefix and the extra second-band sites lie in five pieces. -/
private theorem two_band_reflected_prefix (hn : 7 * V = 8 * U + 4 * r)
    (hr : r ≤ 1) (hw : U + t = V) (hu : 1000 * N ≤ 300 * (7 * V))
    (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    (A ∩ Icc 1 N).card + (A ∩ Icc (N + 1) (2 * V + D)).card ≤
      (A ∩ Icc 1 D).card + (tenRoundHighLo A U t D 1).card + (tenRoundHighLo A U t D 2).card +
      (tenRoundHighHi A U V t D 1).card + (tenRoundHighHi A U V t D 2).card := by
  have hd : Disjoint (A ∩ Icc 1 N) (A ∩ Icc (N + 1) (2 * V + D)) := by
    rw [disjoint_left]
    intro x hx hy
    have h₁ := mem_Icc.mp (mem_inter.mp hx).2
    have h₂ := mem_Icc.mp (mem_inter.mp hy).2
    omega
  have hsub : (A ∩ Icc 1 N) ∪ (A ∩ Icc (N + 1) (2 * V + D)) ⊆
      (A ∩ Icc 1 D) ∪ tenRoundHighLo A U t D 1 ∪ tenRoundHighLo A U t D 2 ∪
      tenRoundHighHi A U V t D 1 ∪ tenRoundHighHi A U V t D 2 := by
    intro x hx
    simp only [mem_union, mem_inter, mem_Icc] at hx
    have hxA := hx.elim And.left And.left
    have := two_band_local hn hr hD hH ha hxA (by omega)
    simp only [tenRoundHighLo, tenRoundHighHi, mem_union, mem_inter, hxA, true_and,
      mem_Icc, mem_Ioc]
    omega
  rw [← card_union_of_disjoint hd]
  refine (card_le_card hsub).trans ?_
  iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact le_rfl

/-- An empty first interval is allowed when the prefix contains band two. -/
private theorem two_band_empty_add {a b c d : ℕ} (hac : a ≤ c)
    (hbc : b < c) (hcd : c ≤ d) :
    twoBandEmpty A V a b + twoBandEmpty A V c d ≤ twoBandEmpty A V a d := by
  unfold twoBandEmpty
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

private theorem two_band_midpoint (hn : 7 * V = 8 * U + 4 * r) :
    twoBandE A V ≤ twoBandEmpty A V (7 * V / 2) (7 * V / 2) := by
  unfold twoBandE twoBandEmpty
  split
  · omega
  · apply card_pos.mpr
    exact ⟨7 * V / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by assumption,
      by rwa [show 7 * V - 7 * V / 2 = 7 * V / 2 by omega]⟩⟩

/-- The ranges charged in bands two and three avoid each other and the midpoint. -/
private theorem two_band_empty_total (hn : 7 * V = 8 * U + 4 * r)
    (hr : r ≤ 1) (hw : U + t = V) (hu : 1000 * N ≤ 300 * (7 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) :
    twoBandEmpty A V (N + 1) (2 * V + 10 * D) + twoBandH A U V t D +
      twoBandK A U V t D + twoBandE A V ≤ twoBandEmpty A V (N + 1) (7 * V / 2) := by
  have h₁ := two_band_empty_add (A := A) (V := V)
    (a := N + 1) (b := 2 * V + 10 * D) (c := 3 * U - 10 * D) (d := 3 * U + t / 2)
    (by omega) (by omega) (by omega)
  have h₂ := two_band_empty_add (A := A) (V := V)
    (a := N + 1) (b := 3 * U + t / 2) (c := 3 * U + t / 2 + 1) (d := 3 * V + 10 * D)
    (by omega) (by omega) (by omega)
  have h₃ := two_band_empty_add (A := A) (V := V)
    (a := N + 1) (b := 3 * V + 10 * D) (c := 7 * V / 2) (d := 7 * V / 2)
    (by omega) (by omega) le_rfl
  have := two_band_midpoint (A := A) hn
  unfold twoBandH twoBandK
  omega

/-- Each site in the truncated second band up to the margin uses a pair. -/
private theorem two_band_reflected_gap (hn : 7 * V = 8 * U + 4 * r)
    (hr : r ≤ 1) (hw : U + t = V) (hl : 282 * (7 * V) ≤ 1000 * N)
    (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    2 * V - N ≤ twoBandG A V N D + D := by
  have h := two_band_charge (l := N + 1) (u := 2 * V - D)
    (X := A ∩ Icc (N + 1) (2 * V + D)) (L := N + 1) (R := 2 * V + 10 * D)
    ha (by omega) (by
      intro y hy
      have := mem_Icc.mp hy
      exact two_band_dense (j := 2) hD hH (by decide) (by decide) (by omega) (by omega)) (by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Icc.mp hyI
      exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩) le_rfl (by omega)
  unfold twoBandG
  omega

/-- The prefix and its pairs pay for all five pieces and every charged slot. -/
private theorem two_band_reflected_count (hn : 7 * V = 8 * U + 4 * r)
    (hr : r ≤ 1) (hw : U + t = V) (hu : 1000 * N ≤ 300 * (7 * V))
    (hA : A ⊆ Icc 1 (7 * V - N - 1)) (ha : Avoids A (7 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card + N + twoBandG A V N D + twoBandH A U V t D + twoBandK A U V t D + twoBandE A V ≤
      7 * V / 2 + (A ∩ Icc 1 D).card + (tenRoundHighLo A U t D 1).card +
      (tenRoundHighLo A U t D 2).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card := by
  have hp := outer_pairs (N := N) (by omega) hA ha
  rw [show Ioc N (7 * V / 2) = Icc (N + 1) (7 * V / 2) by
    ext x
    rw [mem_Ioc, mem_Icc]
    omega] at hp
  have hq := two_band_reflected_prefix hn hr hw hu ha hD ht hH
  have he := two_band_empty_total (A := A) hn hr hw hu hD ht
  unfold twoBandEmpty at he
  unfold twoBandG twoBandEmpty
  omega

/-- Dense sums from band one fill both sides of the third band, apart from
the margins and the pairs counted by the two charges. -/
private theorem two_band_reflected_third (hw : U + t = V)
    (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (he : twoBandH A U V t D + twoBandK A U V t D ≤ 8 * D) :
    t / 2 ≤ (tenRoundHighLo A U t (10 * D) 3).card + 20 * D ∧
    3 * t ≤ (tenRoundHighHi A U V t (10 * D) 3).card + t / 2 + 20 * D := by
  unfold twoBandH twoBandK at he
  constructor
  · have h := two_band_charge (l := 3 * U + D) (u := 3 * U + t / 2)
      (X := tenRoundHighLo A U t (10 * D) 3) (L := 3 * U - 10 * D) (R := 3 * U + t / 2)
      ha (by omega) (by
        intro y hy
        have := mem_Icc.mp hy
        exact two_band_dense (j := 3) hD hH (by decide) (by decide) (by omega) (by omega)) (by
        intro y hy
        obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
        have := mem_Icc.mp hyI
        exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩) (by omega) le_rfl
    omega
  · have h := two_band_charge (l := 3 * U + t / 2 + 1) (u := 3 * V - D)
      (X := tenRoundHighHi A U V t (10 * D) 3) (L := 3 * U + t / 2 + 1) (R := 3 * V + 10 * D)
      ha (by omega) (by
        intro y hy
        have := mem_Icc.mp hy
        exact two_band_dense (j := 3) hD hH (by decide) (by decide) (by omega) (by omega)) (by
        intro y hy
        obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
        have := mem_Icc.mp hyI
        exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr (by omega)⟩) le_rfl (by omega)
    omega

/-- Every side needed for the rank bounds is large. The complementary
count retains the exact charges for the empty pairs and the midpoint. -/
theorem two_band_reflected_split (hn : 7 * V = 8 * U + 4 * r)
    (hr : r ≤ 1) (hw : U + t = V) (hl : 282 * (7 * V) ≤ 1000 * N)
    (hu : 1000 * N ≤ 300 * (7 * V)) (hA : A ⊆ Icc 1 (7 * V - N - 1))
    (ha : Avoids A (7 * V)) (hsize : 7 * V / 2 + 3 * t ≤ A.card + N + (2 * V - N))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    (∀ j ∈ Icc 1 2, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) ∧
    (∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) ∧
    t / 2 ≤ (tenRoundHighLo A U t (10 * D) 3).card + 20 * D ∧
    3 * t ≤ (tenRoundHighHi A U V t (10 * D) 3).card + t / 2 + 20 * D ∧
    A.card + N + twoBandG A V N D + twoBandH A U V t D + twoBandK A U V t D + twoBandE A V ≤
      7 * V / 2 + (A ∩ Icc 1 D).card + (tenRoundHighLo A U t D 1).card +
      (tenRoundHighLo A U t D 2).card + (tenRoundHighHi A U V t D 1).card +
      (tenRoundHighHi A U V t D 2).card := by
  have hc := two_band_reflected_count hn hr hw hu hA ha hD ht hH
  have hg := two_band_reflected_gap hn hr hw hl ha hD ht hH
  have he := card_le_card (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  rw [Nat.card_Icc] at he
  have hx := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 1
  have hy := ten_round_high_lo_cap (A := A) (U := U) (t := t) (D := D) 2
  have h₁ := ten_round_high_hi_cap (A := A) (D := D) hw 1 (by decide)
  have h₂ := ten_round_high_hi_cap (A := A) (D := D) hw 2 (by decide)
  obtain ⟨h₃, h₄⟩ := two_band_reflected_third hw ha hD ht hH (by omega)
  refine ⟨?_, ?_, h₃, h₄, hc⟩
  all_goals
    intro j hj
    have := mem_Icc.mp hj
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> omega

end Erdos361.Reciprocal
