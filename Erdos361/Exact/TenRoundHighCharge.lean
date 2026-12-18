module

public import Erdos361.Exact.TenRoundHighDefs
public import Erdos361.Exact.TenRoundLocal

/-!
# Filling bands and charging omitted subset sums

A dense first band supplies the interiors of the later bands.
Below the midpoint, any such sum must be selected or belong to an
empty pair.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem ten_round_high_dense {A : Finset ℕ} {U V t D j y : ℕ} (_hw : U + t = V)
    (hD : 1200 ≤ D) (_ht : 1000000 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hj : 2 ≤ j) (hk : j ≤ 5) (hl : j * U + D ≤ y)
    (hu : y + D ≤ j * V) : tenRoundHighSum A V y := by
  let H := (Ioc U V \ A).card
  have hholes : H = V - U - (A ∩ Ioc U V).card := by
    have heq := card_sdiff_add_card_inter (Ioc U V) A
    rw [inter_comm, Nat.card_Ioc] at heq
    unfold H
    omega
  have hb : j * (H + j) ≤ 5 * (H + 5) :=
    Nat.mul_le_mul hk (Nat.add_le_add_left hk H)
  have hb' := Nat.mul_le_mul hk hb
  change 1000 * H ≤ D at hH
  have hlo : j * (U + H + j) ≤ y := by
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hj hholes hlo (by omega)
  refine ⟨S, hS.trans inter_subset_left, ?_, hsum⟩
  intro x hx
  have := mem_Ioc.mp (mem_inter.mp (hS hx)).2
  omega

theorem ten_round_high_charge {A X : Finset ℕ} {V l u L R : ℕ}
    (ha : Avoids A (10 * V)) (hu : u < 5 * V)
    (hrep : ∀ y ∈ Icc l u, tenRoundHighSum A V y)
    (hsub : A ∩ Icc l u ⊆ X) (hleft : L ≤ l) (hright : u ≤ R) :
    u + 1 ≤ l + X.card + tenRoundHighEmpty A V L R := by
  let E := (Icc L R).filter (fun y => y ∉ A ∧ 10 * V - y ∉ A)
  have hc : Icc l u ⊆ X ∪ E := by
    intro y hy
    by_cases h : y ∈ A
    · exact mem_union_left _ (hsub (mem_inter.mpr ⟨h, hy⟩))
    obtain ⟨S, hS, hm, hs⟩ := hrep y hy
    have hy' := mem_Icc.mp hy
    refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h, ?_⟩)
    intro hpartner
    have hn : 10 * V - y ∉ S := by
      intro hx
      have := hm _ hx
      omega
    apply ha (insert (10 * V - y) S) (mem_powerset.mpr (insert_subset hpartner hS))
    rw [sum_insert hn, hs]
    omega
  have hbound := (card_le_card hc).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hbound
  change u + 1 ≤ l + X.card + E.card
  omega

end Erdos361.Reciprocal
