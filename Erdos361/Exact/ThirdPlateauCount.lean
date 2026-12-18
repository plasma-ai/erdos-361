module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.BandCountPlateauLower
import Erdos361.Exact.BandCountTop
import Erdos361.Exact.OuterPairs
import all Erdos361.Exact.ThirdGap
import Erdos361.Exact.ThirdMiddle
import all Erdos361.Exact.ThirdWitness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite counts on the plateau above one third

Two terms of the dense interval exclude every prefix site too far
above one third. At the reflected cutoff the midpoint either costs
a site in the middle interval or leaves an empty complementary pair.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- At the reflected cutoff the low term one and the interval
from one quarter through one third leave room for the midpoint
and every site above it. -/
theorem third_plateau_lower {n N : ℕ} (hd : 60 ∣ n) (hn : 60 ≤ n)
    (hl : n / 3 < N) (hu : 2 * N < n) :
    n / 12 + 3 ≤ intervalMaximumSize N n ∧
    n / 2 - N + n / 12 + 2 ≤ intervalMaximumSize (n - N - 1) n := by
  have hlow := band_plateau_lower (k := 3) (u := n / 4) (n := n)
    (by decide) (by omega) (by omega) hl.le (by omega)
  refine ⟨by omega, ?_⟩
  let M := n - N - 1
  let A := insert 1 (Icc (n / 4) (n / 3) ∪ Icc (n / 2) M)
  have hdisj : Disjoint (Icc (n / 4) (n / 3)) (Icc (n / 2) M) := by
    apply disjoint_left.mpr
    intro y hy hy'
    have := mem_Icc.mp hy
    have := mem_Icc.mp hy'
    omega
  have hcard : A.card = n / 2 - N + n / 12 + 2 := by
    unfold A M at *
    rw [card_insert_of_notMem, card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]
    · omega
    · simp only [mem_union, mem_Icc]
      omega
  have hA : A ⊆ Icc 1 M := by
    intro x hx
    simp only [A, M, mem_insert, mem_union, mem_Icc] at hx ⊢
    omega
  rw [← hcard]
  apply le_intervalMaximumSize hA
  intro B hB hs
  have hb := mem_powerset.mp hB
  by_cases hhigh : ∃ y ∈ B, n / 2 ≤ y
  · obtain ⟨y, hy, hhy⟩ := hhigh
    have hyM := (mem_Icc.mp (hA (hb hy))).2
    have hrest : (∑ x ∈ B.erase y, x) + y = n := (sum_erase_add _ _ hy).trans hs
    let R := (B.erase y).erase 1
    have hsum : (∑ x ∈ R, x) ≤ n / 2 ∧ N ≤ ∑ x ∈ R, x := by
      unfold M at hyM
      unfold R
      by_cases h : 1 ∈ B.erase y
      · have := sum_erase_add (B.erase y) (fun x => x) h
        omega
      · rw [erase_eq_of_notMem h]
        omega
    have hr (x : ℕ) (hx : x ∈ R) : n / 4 ≤ x ∧ x ≤ n / 3 := by
      obtain ⟨hx₁, hx'⟩ := mem_erase.mp hx
      obtain ⟨hxy, hxB⟩ := mem_erase.mp hx'
      have := hb hxB
      simp only [A, mem_insert, mem_union, mem_Icc] at this
      have hxsum : x ≤ ∑ z ∈ B.erase y, z :=
        single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hx'
      omega
    rcases le_or_gt R.card 1 with h | h
    · have hle := sum_le_card_nsmul R (fun x => x) (n / 3) (fun x hx => (hr x hx).2)
      rw [smul_eq_mul] at hle
      have := Nat.mul_le_mul_right (n / 3) h
      omega
    · have := third_lower_sum (u := n / 4) (fun x hx => (hr x hx).1) h
      have := Nat.mul_le_mul_right (n / 4) (show 2 ≤ R.card by omega)
      omega
  push Not at hhigh
  apply band_witness_avoids (k := 3) (u := n / 4) (n := n) (M := n / 3) (L := 1)
    (by decide) (by omega) (by omega) (by omega) (by omega) B _ hs
  apply mem_powerset.mpr
  intro x hx
  have hxA := hb hx
  have := hhigh x hx
  simp only [A, mem_insert, mem_union, mem_Icc, mem_Ioc] at hxA ⊢
  omega

/-- The same prefix bound applies below and above the midpoint.
When the midpoint occurs, the middle count saves one site. -/
theorem third_plateau_prefix {A P : Finset ℕ} {n N : ℕ}
    (hd : 60 ∣ n) (hn : 1000000 ≤ n) (hu : 5 * N ≤ 2 * n)
    (hP : P ⊆ Icc 1 N) (hPA : P ⊆ A) (ha : Avoids A n)
    (hh : 1000000 * (Ioc (n / 4) (n / 3) \ P).card ≤ n) :
    P.card + (if n / 2 ∈ A then 1 else 0) ≤ n / 12 + 3 := by
  let H := (Ioc (n / 4) (n / 3) \ P).card
  let b := 4 * (H + 2)
  let M := n / 3 + b
  let W := 3 * n / 10
  let B := 3 * n / 100
  have hav : Avoids P n := fun S hS => ha S (mem_powerset.mpr ((mem_powerset.mp hS).trans hPA))
  have hH : H = n / 3 - n / 4 - (P ∩ Ioc (n / 4) (n / 3)).card := by
    have h := card_sdiff_add_card_inter (Ioc (n / 4) (n / 3)) P
    rw [inter_comm, Nat.card_Ioc] at h
    unfold H
    omega
  have htop (x : ℕ) (hx : x ∈ P) : x ≤ M := by
    have := (mem_Icc.mp (hP hx)).2
    by_contra! h
    unfold M b at h
    change 1000000 * H ≤ n at hh
    exact third_gap_exclude hav hx (by rw [mem_Ioc]; omega) hH
      (by decide : 2 ≤ 2) (by omega) (by omega)
  have hgap := (third_gap_estimates (N := n / 3) hn (by omega) (by omega) hav (by omega)).1
  let U := P.filter (· ≤ W)
  let T := P.filter (fun x => ¬ x ≤ W)
  let E := U.filter (· ≤ B)
  let C := U.filter (fun x => ¬ x ≤ B)
  have hsplit : U.card + T.card = P.card := P.card_filter_add_card_filter_not _
  have hsplit' : E.card + C.card = U.card := U.card_filter_add_card_filter_not _
  have hUP : U ⊆ P := filter_subset _ _
  have hTP : T ⊆ P := filter_subset _ _
  have hEP : E ⊆ P := (filter_subset _ _).trans hUP
  have hCP : C ⊆ P := (filter_subset _ _).trans hUP
  have hE : E ⊆ Icc 1 B := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hP (hEP hx))).1, (mem_filter.mp hx).2⟩
  have hC : C ⊆ Icc 1 W := fun _ hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hP (hCP hx))).1, (mem_filter.mp (mem_filter.mp hx).1).2⟩
  have hT : T ⊆ Ioc W M := fun _ hx =>
    mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hx).2, htop _ (hTP hx)⟩
  have hmid := third_middle (n := n) (by omega) (by omega) (by unfold W; omega)
    (by unfold W; omega) ha (hCP.trans hPA) hC (by
      intro x hx
      have h := (mem_filter.mp hx).2
      unfold B at h
      exact (hgap x (hCP hx)).resolve_left (by omega))
  have hholes : W + T.card + H ≥ n / 3 := by
    have hsub : Ioc W (n / 3) ⊆ T ∪ (Ioc (n / 4) (n / 3) \ P) := by
      intro x hx
      obtain ⟨hxW, hxV⟩ := mem_Ioc.mp hx
      rcases Classical.em (x ∈ P) with h | h
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h, hxW.not_ge⟩))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_Ioc.mpr
          ⟨by unfold W at hxW; omega, hxV⟩, h⟩))
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at h
    unfold H
    omega
  have hsize := card_le_card hT
  rw [Nat.card_Ioc] at hsize
  change 1000000 * H ≤ n at hh
  have hbound := band_plateau_top_card_le (k := 3) (b := b) (by decide)
    (by unfold M; omega) hav hEP hE (by unfold B W; omega) hTP hT rfl
    (by unfold M b B W at *; omega)
  unfold M W at *
  omega

/-- Both finite counts follow from density of the same interval. -/
theorem third_plateau_finite {n N : ℕ} (hd : 60 ∣ n) (hn : 1000000 ≤ n)
    (hl : n / 3 < N) (hu : 5 * N ≤ 2 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → n / 12 ≤ A.card →
      1000000 * (Ioc (n / 4) (n / 3) \ A).card ≤ n) :
    intervalMaximumSize N n = n / 12 + 3 ∧
    intervalMaximumSize (n - N - 1) n = n / 2 - N + n / 12 + 2 := by
  obtain ⟨hlow, hhigh⟩ := third_plateau_lower hd (by omega) hl (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hlow
    intro A hA ha
    by_contra! h
    have := third_plateau_prefix hd hn hu hA (Subset.refl _) ha (hc A hA ha (by omega))
    omega
  · refine le_antisymm (intervalMaximumSize_le ?_) hhigh
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    have hprefix := third_plateau_prefix hd hn hu inter_subset_right inter_subset_left ha
      (hc _ inter_subset_right hav (by omega))
    split at hprefix
    · omega
    · rename_i hmid
      have hpair : n / 2 ∈ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
        rw [mem_filter, mem_Ioc, show n - n / 2 = n / 2 by omega]
        exact ⟨⟨by omega, le_rfl⟩, hmid, hmid⟩
      have : 0 < ((Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card :=
        card_pos.mpr ⟨_, hpair⟩
      omega

end Erdos361.Reciprocal
