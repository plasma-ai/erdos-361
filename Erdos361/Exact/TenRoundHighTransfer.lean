module

public import Erdos361.Exact.TenRoundHighCharge
import Erdos361.Exact.TenRank

/-!
# Charges on the upper sides at seven tenths for arbitrary residues

A short low prefix and one term from each of two upper sides fill a
terminal interval of sums. Any unchosen sum in this interval forces
its complementary pair to be empty.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem round_high_pair_sum {A S X Y : Finset ℕ} {v a b U V s : ℕ}
    (hs : S ⊆ A) (hsmall : ∀ x ∈ S, x ≤ a)
    (hx : X ⊆ A ∩ Ioc a U) (hy : Y ⊆ A ∩ Ioc b V)
    (hx' : 1 ≤ X.card) (hy' : 1 ≤ Y.card) (hsep : U ≤ b) (hv : V ≤ 5 * v)
    (hl : U + V + (∑ x ∈ S, x) < s + min (U - a) (V - b))
    (hu : s ≤ a + X.card + (b + Y.card) + (∑ x ∈ S, x)) :
    tenRoundHighSum A v s := by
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

/-- The third band has only 3(V-U) - t/2 - 1 upper sites in the prefix.
Every additional term contributes to the loss G. -/
private theorem round_high_third_capacity {A : Finset ℕ} {U V t D : ℕ}
    (hw : U + t = V) (ht : 0 < t) :
    tenRoundHighB A U V t D 3 + 1 ≤ (tenRoundHighG A V D : ℤ) := by
  have hsub : tenRoundHighHi A U V t D 3 ⊆
      Ioc (3 * U + t / 2) (3 * V - 1) ∪ (A ∩ Icc (3 * V) (3 * V + D)) := by
    intro x hx
    obtain ⟨hxA, hxi⟩ := mem_inter.mp hx
    obtain ⟨hxl, hxu⟩ := mem_Ioc.mp hxi
    by_cases h : x < 3 * V
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hxl, by omega⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hxA, mem_Icc.mpr ⟨by omega, hxu⟩⟩)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at hcount
  unfold tenRoundHighB tenRoundHighG
  omega

private theorem round_high_top_bound (A : Finset ℕ) (U V t D j : ℕ) :
    (tenRoundHighHi A U V t D j).card ≤ j * V + D - (j * U + t / 2) := by
  unfold tenRoundHighHi
  exact (card_le_card inter_subset_right).trans_eq (Nat.card_Ioc _ _)

/-- Fill the fourth upper side by sums of four first-band terms in the
interior, then by the low prefix and a pair of labels one and three. -/
private theorem round_high_fourth_transfer {A S : Finset ℕ} {U V t r D p : ℕ}
    (hn : 10 * V = 11 * U + r) (hr : r ≤ 10) (hw : U + t = V)
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t D 3 + ↑p ≤ tenRoundHighB A U V t D 4 +
      ↑(tenRoundHighEmpty A V (4 * U + t / 2 + 1) (4 * V + 10 * D)) := by
  let u := 4 * U + 2 * (t / 2) + (tenRoundHighHi A U V t D 1).card +
    (tenRoundHighHi A U V t D 3).card + p
  have htop : u ≤ 4 * V + 10 * D := by
    have := round_high_top_bound A U V t D 1
    have := round_high_top_bound A U V t D 3
    unfold u
    omega
  have hrep (y : ℕ) (hy : y ∈ Icc (4 * U + t / 2 + 1) u) : tenRoundHighSum A V y := by
    obtain ⟨hl, hyu⟩ := mem_Icc.mp hy
    by_cases hm : y + D ≤ 4 * V
    · exact ten_round_high_dense hw hD ht hH (j := 4) (by decide) (by decide) (by omega) hm
    have h₁ := hsize 1 (by simp)
    have h₃ := hsize 3 (by simp)
    unfold u at hyu
    exact round_high_pair_sum (hs.trans inter_subset_left)
      (fun x hx => by have := mem_Icc.mp (mem_inter.mp (hs hx)).2; omega)
      (X := tenRoundHighHi A U V t D 1) (Y := tenRoundHighHi A U V t D 3)
      (a := 1 * U + t / 2) (b := 3 * U + t / 2) (U := 1 * V + D) (V := 3 * V + D)
      Subset.rfl Subset.rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub : A ∩ Icc (4 * U + t / 2 + 1) u ⊆ tenRoundHighHi A U V t D 4 := by
    intro x hx
    obtain ⟨hxA, hxi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hxi
    have := ten_round_local_half hn ha hD hH hxA (by omega)
    exact mem_inter.mpr ⟨hxA, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have h := ten_round_high_charge ha (by omega) hrep hsub le_rfl htop
  unfold tenRoundHighB
  unfold u at h
  omega

/-- Every sum beyond the prefix uses a third-band slot or charges an
empty pair, including those sums just past 3V + D. -/
private theorem round_high_third_transfer {A S : Finset ℕ} {U V t r D p : ℕ}
    (hn : 10 * V = 11 * U + r) (hr : r ≤ 10) (hw : U + t = V)
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t D 2 + ↑p + 1 ≤
      (tenRoundHighG A V D : ℤ) := by
  let u := 3 * U + 2 * (t / 2) + (tenRoundHighHi A U V t D 1).card +
    (tenRoundHighHi A U V t D 2).card + p
  have htop : u ≤ 3 * V + 10 * D := by
    have := round_high_top_bound A U V t D 1
    have := round_high_top_bound A U V t D 2
    unfold u
    omega
  have hrep (y : ℕ) (hy : y ∈ Icc (3 * V) u) : tenRoundHighSum A V y := by
    obtain ⟨hl, hyu⟩ := mem_Icc.mp hy
    have h₁ := hsize 1 (by simp)
    have h₂ := hsize 2 (by simp)
    unfold u at hyu
    exact round_high_pair_sum (hs.trans inter_subset_left)
      (fun x hx => by have := mem_Icc.mp (mem_inter.mp (hs hx)).2; omega)
      (X := tenRoundHighHi A U V t D 1) (Y := tenRoundHighHi A U V t D 2)
      (a := 1 * U + t / 2) (b := 2 * U + t / 2) (U := 1 * V + D) (V := 2 * V + D)
      Subset.rfl Subset.rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsub : A ∩ Icc (3 * V) u ⊆ A ∩ Icc (3 * V) (3 * V + D) := by
    intro x hx
    obtain ⟨hxA, hxi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hxi
    have := ten_round_local_half hn ha hD hH hxA (by omega)
    exact mem_inter.mpr ⟨hxA, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have h := ten_round_high_charge ha (by omega) hrep hsub le_rfl htop
  unfold tenRoundHighB tenRoundHighG
  unfold u at h
  omega

theorem ten_round_high_transfer {A S : Finset ℕ} {U V t r D p : ℕ}
    (hn : 10 * V = 11 * U + r) (hr : r ≤ 10) (hw : U + t = V)
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenRoundHighHi A U V t D j).card + t / 2 + 20 * D) :
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t D 3 + ↑p ≤ tenRoundHighB A U V t D 4 +
      ↑(tenRoundHighEmpty A V (4 * U + t / 2 + 1) (4 * V + 10 * D)) ∧
    tenRoundHighB A U V t D 3 + 1 ≤ (tenRoundHighG A V D : ℤ) ∧
    tenRoundHighB A U V t D 1 + tenRoundHighB A U V t D 2 + ↑p + 1 ≤
      (tenRoundHighG A V D : ℤ) :=
  ⟨round_high_fourth_transfer hn hr hw ha hD ht hH hs hp hu hsize,
    round_high_third_capacity hw (by omega),
    round_high_third_transfer hn hr hw ha hD ht hH hs hp hu hsize⟩

end Erdos361.Reciprocal
