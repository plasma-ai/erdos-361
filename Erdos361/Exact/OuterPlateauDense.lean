module

public import Erdos361.Exact.CriticalSeparation

/-! # Sums inside a dense interval on the outer plateau -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A common margin suffices for all sums with two through m terms. -/
theorem outer_plateau_dense {A : Finset ℕ} {m U V T j y : ℕ}
    (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T)
    (hj : 2 ≤ j) (hk : j ≤ m) (hl : j * U + T ≤ y) (hu : y + T ≤ j * V) :
    ∃ S ⊆ A ∩ Ioc U V, S.card = j ∧ ∑ x ∈ S, x = y := by
  let H := (Ioc U V \ A).card
  have hh : H = V - U - (A ∩ Ioc U V).card := by
    have he := card_sdiff_add_card_inter (Ioc U V) A
    rw [inter_comm, Nat.card_Ioc] at he
    unfold H
    omega
  have h₁ := Nat.mul_le_mul hk (Nat.add_le_add_left hk H)
  have h₂ : j * (j * (H + j)) ≤ T := (Nat.mul_le_mul hk h₁).trans hH
  have h₃ := Nat.le_mul_of_pos_left (j * (H + j)) (by omega : 0 < j)
  apply exists_dense_interval_sum hj hh
  · rw [Nat.add_assoc, Nat.mul_add]
    omega
  · omega

end Erdos361.Reciprocal
