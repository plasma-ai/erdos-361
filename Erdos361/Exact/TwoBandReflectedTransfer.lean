module

public import Erdos361.Exact.TwoBandReflectedCharge
import Erdos361.Exact.TwoBandLocal
import Erdos361.Exact.TenHighLeftRank
import all Erdos361.Exact.TenRank
import all Erdos361.Exact.TenRoundHighTransfer
import Erdos361.Exact.RestrictedSum

/-!
# Charging sums in the second and third bands of order seven

The first band supplies all interior sites. Near an endpoint use
two ranks and, on the upper side, a common subset of low terms.
Every unselected sum forces an empty complementary pair.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

variable {A S : Finset ℕ} {U V t r D N p : ℕ}

/-- The lower ends of bands one and two supply sums up to the
split in band three. -/
theorem two_band_left_transfer (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1)
    (hw : U + t = V) (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hl : ∀ j ∈ Icc 1 2, t / 2 ≤ (tenRoundHighLo A U t D j).card + 20 * D) :
    tenRoundHighA A U t D 1 + tenRoundHighA A U t D 2 ≤
      tenRoundHighA A U t (10 * D) 3 + twoBandH A U V t D + 1 := by
  have hX : tenRoundHighLo A U t D 1 ⊆ A ∩ Icc (1 * U - D) (1 * U + t / 2) := Subset.rfl
  have hY : tenRoundHighLo A U t D 2 ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2) := Subset.rfl
  have hx := hl 1 (by decide)
  have hy := hl 2 (by decide)
  have cx := card_le_card (hX.trans inter_subset_right)
  have cy := card_le_card (hY.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy
  let l := 3 * U + 2 * (t / 2) + 2 - ((tenRoundHighLo A U t D 1).card +
    (tenRoundHighLo A U t D 2).card)
  have hleft : 3 * U - 10 * D ≤ l := by unfold l; omega
  have hrep (y : ℕ) (hy : y ∈ Icc l (3 * U + t / 2)) : twoBandSum A V y := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
    rcases le_or_gt y (3 * U + D) with h | h
    · unfold l at h₁
      exact ten_high_left_pair (s := y) (M := 7 * V / 2) hX hY
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact two_band_dense hD hH (j := 3) (by decide) (by decide) h.le (by omega)
  have hsub : A ∩ Icc l (3 * U + t / 2) ⊆ tenRoundHighLo A U t (10 * D) 3 := by
    intro y hy
    obtain ⟨hyA, hI⟩ := mem_inter.mp hy
    have := mem_Icc.mp hI
    exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩
  have h := two_band_charge ha (by omega) hrep hsub hleft le_rfl
  unfold tenRoundHighA twoBandH
  unfold l at h
  omega

/-- Charge sums from two different bands above the third split. -/
theorem two_band_right_transfer (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1)
    (hw : U + t = V) (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hh : ∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t D 2 + p ≤
      tenRoundHighB A U V t (10 * D) 3 + twoBandK A U V t D := by
  let u := 3 * U + 2 * (t / 2) + (tenRoundHighHi A U V t D 1).card +
    (tenRoundHighHi A U V t D 2).card + p
  have htop : u ≤ 3 * V + 10 * D := by
    have := round_high_top_bound A U V t D 1
    have := round_high_top_bound A U V t D 2
    unfold u
    omega
  have hrep (y : ℕ) (hy : y ∈ Icc (3 * U + t / 2 + 1) u) : twoBandSum A V y := by
    obtain ⟨hl, hyu⟩ := mem_Icc.mp hy
    by_cases hm : y + D ≤ 3 * V
    · exact two_band_dense hD hH (j := 3) (by decide) (by decide) (by omega) hm
    have h₁ := hh 1 (by decide)
    have h₂ := hh 2 (by decide)
    unfold u at hyu
    obtain ⟨T, hT, hmax, hsum⟩ := round_high_pair_sum (v := V / 2) (s := y)
      (hs.trans inter_subset_left)
      (fun x hx => by have := mem_Icc.mp (mem_inter.mp (hs hx)).2; omega)
      (X := tenRoundHighHi A U V t D 1) (Y := tenRoundHighHi A U V t D 2)
      (a := 1 * U + t / 2) (b := 2 * U + t / 2) (U := 1 * V + D) (V := 2 * V + D)
      Subset.rfl Subset.rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨T, hT, fun x hx => by have := hmax x hx; omega, hsum⟩
  have hsub : A ∩ Icc (3 * U + t / 2 + 1) u ⊆ tenRoundHighHi A U V t (10 * D) 3 := by
    intro y hy
    obtain ⟨hyA, hI⟩ := mem_inter.mp hy
    have := mem_Icc.mp hI
    exact mem_inter.mpr ⟨hyA, mem_Ioc.mpr (by omega)⟩
  have h := two_band_charge ha (by omega) hrep hsub le_rfl htop
  unfold tenRoundHighB twoBandK
  unfold u at h
  omega

/-- A reflected pair of distinct terms at the top of the first band. -/
private theorem two_band_double {y : ℕ} (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1)
    (hw : U + t = V) (ht : 1000000 * D ≤ t)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hx : 2 ≤ (tenRoundHighHi A U V t D 1).card) (hy : 2 * V < y + D)
    (htop : y + 1 ≤ 2 * (U + t / 2 + (tenRoundHighHi A U V t D 1).card) + p) :
    twoBandSum A V y := by
  have hX : tenRoundHighHi A U V t D 1 ⊆ Ioc (U + t / 2) (V + D) := by
    simpa only [one_mul] using (show tenRoundHighHi A U V t D 1 ⊆
      Ioc (1 * U + t / 2) (1 * V + D) from inter_subset_right)
  obtain ⟨X, hsub, hcard, heq, hrev⟩ := rank_reflect hX hx
  have hcap := card_le_card hsub
  rw [Nat.card_Icc] at hcap
  obtain ⟨Y, hY, hYc, hsum⟩ := exists_restricted_sum
    (s := 2 * (V + D + 1) - (y - p)) (j := 2) hsub (by decide)
    (by omega) (by omega) (fun _ _ _ => by omega)
  obtain ⟨Z, hZ, _, hsum'⟩ := hrev Y hY hYc
  have hsmall (x : ℕ) (h : x ∈ S) := (mem_Icc.mp (mem_inter.mp (hs h)).2).2
  have hdis : Disjoint S Z := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    have := hsmall x h₁
    have := mem_Ioc.mp (hX (hZ h₂))
    omega
  refine ⟨S ∪ Z, union_subset (hs.trans inter_subset_left) (hZ.trans inter_subset_left), ?_, ?_⟩
  · intro x h
    rcases mem_union.mp h with h | h
    · have := hsmall x h
      omega
    · have := mem_Ioc.mp (hX (hZ h))
      omega
  rw [sum_union hdis]
  omega

/-- Count selected sites after the cutoff in two ways, by the
remaining capacity through N and by sums of two first-band terms. -/
theorem two_band_second_transfer (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1)
    (hw : U + t = V) (hl : 282 * (7 * V) ≤ 1000 * N) (ha : Avoids A (7 * V))
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hh : ∀ j ∈ Icc 1 2, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) :
    2 * (V : ℤ) + tenRoundHighB A U V t D 2 ≤ (N : ℤ) + twoBandG A V N D ∧
    2 * (V : ℤ) + 2 * tenRoundHighB A U V t D 1 + p ≤ (N : ℤ) + twoBandG A V N D + 1 := by
  constructor
  · have hsub : tenRoundHighHi A U V t D 2 ⊆
        Ioc (2 * U + t / 2) N ∪ (A ∩ Icc (N + 1) (2 * V + D)) := by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Ioc.mp hyI
      by_cases h : y ≤ N
      · exact mem_union_left _ (mem_Ioc.mpr (by omega))
      · exact mem_union_right _ (mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩)
    have hcount := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at hcount
    unfold tenRoundHighB twoBandG
    omega
  · let u := 2 * (U + t / 2 + (tenRoundHighHi A U V t D 1).card) + p - 1
    have htop : u ≤ 2 * V + 10 * D := by
      have := round_high_top_bound A U V t D 1
      unfold u
      omega
    have hrep (y : ℕ) (hy : y ∈ Icc (N + 1) u) : twoBandSum A V y := by
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
      rcases le_or_gt (y + D) (2 * V) with h | h
      · exact two_band_dense hD hH (j := 2) (by decide) (by decide) (by omega) h
      have := hh 1 (by decide)
      unfold u at h₂
      exact two_band_double hn hr hw ht hs hp hu (by omega) h (by omega)
    have hsub : A ∩ Icc (N + 1) u ⊆ A ∩ Icc (N + 1) (2 * V + D) := by
      intro y hy
      obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
      have := mem_Icc.mp hyI
      have := two_band_local hn hr hD hH ha hyA (by omega)
      exact mem_inter.mpr ⟨hyA, mem_Icc.mpr (by omega)⟩
    have h := two_band_charge ha (by omega) hrep hsub le_rfl htop
    unfold tenRoundHighB twoBandG
    unfold u at h
    omega

end Erdos361.Reciprocal
