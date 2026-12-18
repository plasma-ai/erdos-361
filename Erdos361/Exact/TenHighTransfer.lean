module

public import Erdos361.Exact.TenHighCharge
import Erdos361.Exact.TenRank

/-!
# Charges on the upper sides at seven tenths

A short low prefix and one term from each of two upper sides fill a
terminal interval of sums. Any unchosen sum in this interval forces
its complementary pair to be empty.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem high_pair_sum {A S X Y : Finset ℕ} {t a b U V s : ℕ}
    (hs : S ⊆ A) (hsmall : ∀ x ∈ S, x ≤ a)
    (hx : X ⊆ A ∩ Ioc a U) (hy : Y ⊆ A ∩ Ioc b V)
    (hx' : 1 ≤ X.card) (hy' : 1 ≤ Y.card) (hsep : U ≤ b) (hv : V ≤ 55 * t)
    (hl : U + V + (∑ x ∈ S, x) < s + min (U - a) (V - b))
    (hu : s ≤ a + X.card + (b + Y.card) + (∑ x ∈ S, x)) :
    tenHighSum A t s := by
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hbound := card_le_card hX
  rw [Nat.card_Ioc] at hbound
  obtain ⟨P, hp, Q, hq, R, hr, _, _, _, he⟩ :=
    ten_rank_high (i := 1) (j := 1) (k := 0) (s := s - ∑ x ∈ S, x)
      hX hY (empty_subset (Ioc 0 0)) (by decide) (by decide) hx' hy' (by decide)
      (by omega) (by omega)
  rw [subset_empty.mp hr, sum_empty] at he
  have hsp : Disjoint S P := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    exact (not_lt_of_ge (hsmall x h₁)) (mem_Ioc.mp (hX (hp h₂))).1
  have hsq : Disjoint S Q := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    have := hsmall x h₁
    have := mem_Ioc.mp (hY (hq h₂))
    omega
  have hpq : Disjoint P Q := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    have := mem_Ioc.mp (hX (hp h₁))
    have := mem_Ioc.mp (hY (hq h₂))
    omega
  refine ⟨S ∪ (P ∪ Q), union_subset hs (union_subset ((hp.trans hx).trans inter_subset_left)
    ((hq.trans hy).trans inter_subset_left)), ?_, ?_⟩
  · have hYc := card_le_card hY
    rw [Nat.card_Ioc] at hYc
    intro x hm
    rcases mem_union.mp hm with h | h
    · have := hsmall x h
      omega
    rcases mem_union.mp h with h | h
    · have := mem_Ioc.mp (hX (hp h))
      omega
    · exact (mem_Ioc.mp (hY (hq h))).2.trans hv
  rw [sum_union (disjoint_union_right.mpr ⟨hsp, hsq⟩), sum_union hpq]
  omega

/-- The third band has only 3t - t/2 - 1 upper sites in the prefix.
Every additional term contributes to the loss G. -/
private theorem high_third_capacity {A : Finset ℕ} {t D : ℕ} (ht : 0 < t) :
    tenHighB A t D 3 + 1 ≤ (tenHighG A t D : ℤ) := by
  have hsub : tenHighHi A t D 3 ⊆
      Ioc (30 * t + t / 2) (33 * t - 1) ∪ (A ∩ Icc (33 * t) (33 * t + D)) := by
    intro x hx
    obtain ⟨hxA, hxl, hxu⟩ := (show x ∈ A ∧ 30 * t + t / 2 < x ∧ x ≤ 33 * t + D by
      simpa only [tenHighHi, mem_inter, mem_Ioc] using hx)
    by_cases h : x < 33 * t
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hxl, by omega⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hxA, mem_Icc.mpr ⟨by omega, hxu⟩⟩)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at hcount
  unfold tenHighB tenHighG
  omega

private theorem high_top_bound (A : Finset ℕ) (t D j : ℕ) :
    (tenHighHi A t D j).card ≤ 11 * j * t + D - (10 * j * t + t / 2) := by
  unfold tenHighHi
  exact (card_le_card inter_subset_right).trans_eq (Nat.card_Ioc _ _)

/-- Fill the fourth upper side by sums of four first-band terms in the
interior, then by the low prefix and a pair of labels one and three. -/
private theorem high_fourth_transfer {A S : Finset ℕ} {t D p : ℕ}
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    tenHighB A t D 1 + tenHighB A t D 3 + ↑p ≤ tenHighB A t D 4 +
      ↑(tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D)) := by
  let u := 40 * t + 2 * (t / 2) + (tenHighHi A t D 1).card + (tenHighHi A t D 3).card + p
  have htop : u ≤ 44 * t + 10 * D := by
    have := high_top_bound A t D 1
    have := high_top_bound A t D 3
    unfold u
    omega
  have hrep (y : ℕ) (hy : y ∈ Icc (40 * t + t / 2 + 1) u) : tenHighSum A t y := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp hy
    by_cases hm : y + D ≤ 44 * t
    · exact ten_high_dense hD ht hH (j := 4) (by decide) (by decide) (by omega) hm
    have h₁ := hsize 1 (by simp)
    have h₃ := hsize 3 (by simp)
    unfold u at hr
    exact high_pair_sum (hs.trans inter_subset_left)
      (fun x hx => by have := mem_Icc.mp (mem_inter.mp (hs hx)).2; omega)
      (X := tenHighHi A t D 1) (Y := tenHighHi A t D 3)
      (a := 10 * t + t / 2) (b := 30 * t + t / 2) (U := 11 * t + D) (V := 33 * t + D)
      Subset.rfl Subset.rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub : A ∩ Icc (40 * t + t / 2 + 1) u ⊆ tenHighHi A t D 4 := by
    intro x hx
    obtain ⟨hxA, hxi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hxi
    have := ten_local_half ha hD hH hxA (by omega)
    exact mem_inter.mpr ⟨hxA, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have h := ten_high_charge ha (by omega) hrep hsub le_rfl htop
  unfold tenHighB
  unfold u at h
  omega

/-- Every sum beyond the prefix uses a third-band slot or charges an
empty pair, including those sums just past 33t + D. -/
private theorem high_third_transfer {A S : Finset ℕ} {t D p : ℕ}
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    tenHighB A t D 1 + tenHighB A t D 2 + ↑p + 1 ≤ (tenHighG A t D : ℤ) := by
  let u := 30 * t + 2 * (t / 2) + (tenHighHi A t D 1).card + (tenHighHi A t D 2).card + p
  have htop : u ≤ 33 * t + 10 * D := by
    have := high_top_bound A t D 1
    have := high_top_bound A t D 2
    unfold u
    omega
  have hrep (y : ℕ) (hy : y ∈ Icc (33 * t) u) : tenHighSum A t y := by
    obtain ⟨hl, hr⟩ := mem_Icc.mp hy
    have h₁ := hsize 1 (by simp)
    have h₂ := hsize 2 (by simp)
    unfold u at hr
    exact high_pair_sum (hs.trans inter_subset_left)
      (fun x hx => by have := mem_Icc.mp (mem_inter.mp (hs hx)).2; omega)
      (X := tenHighHi A t D 1) (Y := tenHighHi A t D 2)
      (a := 10 * t + t / 2) (b := 20 * t + t / 2) (U := 11 * t + D) (V := 22 * t + D)
      Subset.rfl Subset.rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub : A ∩ Icc (33 * t) u ⊆ A ∩ Icc (33 * t) (33 * t + D) := by
    intro x hx
    obtain ⟨hxA, hxi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hxi
    have := ten_local_half ha hD hH hxA (by omega)
    exact mem_inter.mpr ⟨hxA, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have h := ten_high_charge ha (by omega) hrep hsub le_rfl htop
  unfold tenHighB tenHighG
  unfold u at h
  omega

theorem ten_high_transfer {A S : Finset ℕ} {t D p : ℕ}
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    tenHighB A t D 1 + tenHighB A t D 3 + ↑p ≤ tenHighB A t D 4 +
      ↑(tenHighEmpty A t (40 * t + t / 2 + 1) (44 * t + 10 * D)) ∧
    tenHighB A t D 3 + 1 ≤ (tenHighG A t D : ℤ) ∧
    tenHighB A t D 1 + tenHighB A t D 2 + ↑p + 1 ≤ (tenHighG A t D : ℤ) :=
  ⟨high_fourth_transfer ha hD ht hH hs hp hu hsize, high_third_capacity (by omega),
    high_third_transfer ha hD ht hH hs hp hu hsize⟩

end Erdos361.Reciprocal
