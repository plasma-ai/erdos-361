module

public import Erdos361.Exact.CriticalSeparation

/-! # Confinement to two bands at order nine -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fourth_local_two_gap {A : Finset ℕ} {U V D x : ℕ}
    (ha : Avoids A (10 * U)) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc U V \ A).card ≤ D)
    (hx : x ∈ A) (hout : x ≤ U ∨ V < x) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 10)
    (hlo : k * U + D + x ≤ 10 * U) (hhi : 10 * U + D ≤ k * V + x + 6) :
    False := by
  let H := (Finset.Ioc U V \ A).card
  have hholes : H = V - U - (A ∩ Finset.Ioc U V).card := by
    have heq := Finset.card_sdiff_add_card_inter (Finset.Ioc U V) A
    rw [Finset.inter_comm, Nat.card_Ioc] at heq
    unfold H
    omega
  have hb : k * (H + k) ≤ 10 * (H + 10) :=
    Nat.mul_le_mul hk' (Nat.add_le_add_left hk' H)
  have hb' := Nat.mul_le_mul hk' hb
  change 1000 * H ≤ D at hH
  have hl : k * (U + H + k) ≤ 10 * U - x := by
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  have hu : 10 * U - x + k * (k * (H + k)) ≤ k * V := by omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hholes hl hu
  have hxS : x ∉ S := by
    intro h
    have := Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS h)).2
    omega
  apply ha (insert x S) (Finset.mem_powerset.mpr
    (Finset.insert_subset hx (hS.trans Finset.inter_subset_left)))
  rw [Finset.sum_insert hxS, hsum]
  omega

/-- A term in a gap would admit a completion by nine, eight or
seven distinct terms of the first band. -/
theorem fourth_local_two_local {A : Finset ℕ} {U V r D : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc U V \ A).card ≤ D) (ha : Avoids A (10 * U))
    {x : ℕ} (hx : x ∈ A) (hx' : 100 * x ≤ 25 * (10 * U)) :
    x ≤ D ∨ U - D ≤ x ∧ x ≤ V + D ∨ 2 * U - D ≤ x ∧ x ≤ 2 * V + D := by
  by_contra h
  by_cases h₁ : x ≤ V + D
  · exact fourth_local_two_gap ha hD hH hx (by omega) (k := 9) (by decide) (by decide) (by omega) (by omega)
  by_cases h₂ : x ≤ 2 * V + D
  · exact fourth_local_two_gap ha hD hH hx (by omega) (k := 8) (by decide) (by decide) (by omega) (by omega)
  exact fourth_local_two_gap ha hD hH hx (by omega) (k := 7) (by decide) (by decide) (by omega) (by omega)

end Erdos361.Reciprocal
