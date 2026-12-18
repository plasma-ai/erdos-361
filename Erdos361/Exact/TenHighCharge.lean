module

public import Erdos361.Exact.TenHighDefs

/-!
# Filling bands and charging omitted subset sums

A dense first band supplies the interiors of the later bands.
Below the midpoint, any such sum must be selected or belong to an
empty pair.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem ten_high_dense {A : Finset ℕ} {t D j y : ℕ}
    (hD : 1200 ≤ D) (_ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D)
    (hj : 2 ≤ j) (hk : j ≤ 5) (hl : 10 * j * t + D ≤ y)
    (hu : y + D ≤ 11 * j * t) : tenHighSum A t y := by
  let H := (Ioc (10 * t) (11 * t) \ A).card
  have hholes : H = 11 * t - 10 * t - (A ∩ Ioc (10 * t) (11 * t)).card := by
    have heq := card_sdiff_add_card_inter (Ioc (10 * t) (11 * t)) A
    rw [inter_comm, Nat.card_Ioc] at heq
    unfold H
    omega
  have hb : j * (H + j) ≤ 5 * (H + 5) :=
    Nat.mul_le_mul hk (Nat.add_le_add_left hk H)
  have hb' := Nat.mul_le_mul hk hb
  change 1000 * H ≤ D at hH
  rw [Nat.mul_comm 10 j, Nat.mul_assoc] at hl
  rw [Nat.mul_comm 11 j, Nat.mul_assoc] at hu
  have hlo : j * (10 * t + H + j) ≤ y := by
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hj hholes hlo (by omega)
  refine ⟨S, hS.trans inter_subset_left, ?_, hsum⟩
  intro x hx
  have := mem_Ioc.mp (mem_inter.mp (hS hx)).2
  omega

theorem ten_high_charge {A X : Finset ℕ} {t l u L U : ℕ}
    (ha : Avoids A (110 * t)) (hu : u < 55 * t)
    (hrep : ∀ y ∈ Icc l u, tenHighSum A t y)
    (hsub : A ∩ Icc l u ⊆ X) (hleft : L ≤ l) (hright : u ≤ U) :
    u + 1 ≤ l + X.card + tenHighEmpty A t L U := by
  let E := (Icc L U).filter (fun y => y ∉ A ∧ 110 * t - y ∉ A)
  have hc : Icc l u ⊆ X ∪ E := by
    intro y hy
    by_cases h : y ∈ A
    · exact mem_union_left _ (hsub (mem_inter.mpr ⟨h, hy⟩))
    obtain ⟨S, hS, hm, hs⟩ := hrep y hy
    have hy' := mem_Icc.mp hy
    refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h, ?_⟩)
    intro hpartner
    have hn : 110 * t - y ∉ S := by
      intro hx
      have := hm _ hx
      omega
    apply ha (insert (110 * t - y) S) (mem_powerset.mpr (insert_subset hpartner hS))
    rw [sum_insert hn, hs]
    omega
  have hbound := (card_le_card hc).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hbound
  change u + 1 ≤ l + X.card + E.card
  omega

end Erdos361.Reciprocal
