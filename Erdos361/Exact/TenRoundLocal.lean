module

public import Erdos361.Exact.CriticalSeparation

/-!
# Confinement to the bands at three tenths

Write V = n / 10 and U = ⌊n / 11⌋. A point in the gap after the j-th band would admit
a completion to n by 10 - j distinct terms of the first band.
The margin D allows for the holes in that band.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem ten_round_gap {A : Finset ℕ} {U V D x : ℕ}
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc U V \ A).card ≤ D)
    (hx : x ∈ A) (hout : x ≤ U ∨ V < x) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 10)
    (hlo : k * U + D + x ≤ 10 * V) (hhi : 10 * V + D ≤ k * V + x) :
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
  have hl : k * (U + H + k) ≤ 10 * V - x := by
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  have hu : 10 * V - x + k * (k * (H + k)) ≤ k * V := by omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hholes hl hu
  have hxS : x ∉ S := by
    intro h
    have := Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS h)).2
    omega
  apply ha (insert x S) (Finset.mem_powerset.mpr
    (Finset.insert_subset hx (hS.trans Finset.inter_subset_left)))
  rw [Finset.sum_insert hxS, hsum]
  omega

/-- The same bound through the midpoint includes two more bands for
the complementary cutoff. No restriction is needed on the larger terms. -/
theorem ten_round_local_half {A : Finset ℕ} {U V r D : ℕ}
    (hn : 10 * V = 11 * U + r) (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc U V \ A).card ≤ D)
    {x : ℕ} (hx : x ∈ A) (hhalf : x ≤ 5 * V) :
    x ≤ D ∨ (U ≤ x + D ∧ x ≤ V + D) ∨
      (2 * U ≤ x + D ∧ x ≤ 2 * V + D) ∨ (3 * U ≤ x + D ∧ x ≤ 3 * V + D) ∨
      (4 * U ≤ x + D ∧ x ≤ 4 * V + D) ∨ (5 * U ≤ x + D ∧ x ≤ 5 * V) := by
  by_contra h
  by_cases h₁ : x ≤ V + D
  · exact ten_round_gap ha hD hH hx (by omega) (k := 10) (by decide) (by decide) (by omega) (by omega)
  by_cases h₂ : x ≤ 2 * V + D
  · exact ten_round_gap ha hD hH hx (by omega) (k := 9) (by decide) (by decide) (by omega) (by omega)
  by_cases h₃ : x ≤ 3 * V + D
  · exact ten_round_gap ha hD hH hx (by omega) (k := 8) (by decide) (by decide) (by omega) (by omega)
  by_cases h₄ : x ≤ 4 * V + D
  · exact ten_round_gap ha hD hH hx (by omega) (k := 7) (by decide) (by decide) (by omega) (by omega)
  exact ten_round_gap ha hD hH hx (by omega) (k := 6) (by decide) (by decide) (by omega) (by omega)

/-- At the lower cutoff, every term is within D of zero or one of
the three closed bands. -/
theorem ten_round_local {A : Finset ℕ} {U V r D : ℕ}
    (hn : 10 * V = 11 * U + r) (hr : r ≤ 10)
    (hA : A ⊆ Finset.Icc 1 (3 * V))
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D)
    (hH : 1000 * (Finset.Ioc U V \ A).card ≤ D)
    {x : ℕ} (hx : x ∈ A) :
    x ≤ D ∨ (U ≤ x + D ∧ x ≤ V + D) ∨
      (2 * U ≤ x + D ∧ x ≤ 2 * V + D) ∨ (3 * U ≤ x + D ∧ x ≤ 3 * V) := by
  have hx' := (Finset.mem_Icc.mp (hA hx)).2
  have := ten_round_local_half hn ha hD hH hx (by omega)
  omega

end Erdos361.Reciprocal
