module

public import Erdos361.Exact.FourthLocalTwoDefs
public import Erdos361.Exact.TenRoundHighCharge

/-! # Filling the interiors of the later bands below the midpoint -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem fourth_local_two_dense {A : Finset ℕ} {U V r D j y : ℕ}
    (hn : 10 * U = 9 * V + 3 * r)
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hj : 2 ≤ j) (hk : j ≤ 4) (hl : j * U + D ≤ y)
    (hu : y + D ≤ j * V) : tenRoundHighSum A U y := by
  let H := (Ioc U V \ A).card
  have hholes : H = V - U - (A ∩ Ioc U V).card := by
    have heq := card_sdiff_add_card_inter (Ioc U V) A
    rw [inter_comm, Nat.card_Ioc] at heq
    unfold H
    omega
  have hb : j * (H + j) ≤ 4 * (H + 4) :=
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

end Erdos361.Reciprocal
