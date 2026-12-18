module

public import Erdos361.Exact.CriticalSeparation

/-!
# Confinement to the bands of order nine

Write n = 10U = 9V + r. A term in the gap after band j
can be completed to n by 9 - j distinct terms from the first
band. The margin D allows for the holes and the remainder r.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem final_nine_gap {A : Finset ℕ} {n U V D x : ℕ}
    (ha : Avoids A n) (hD : 1200 ≤ D) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hx : x ∈ A) (hout : x ≤ U ∨ V < x) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 9)
    (hlo : k * U + D + x ≤ n) (hhi : n + D ≤ k * V + x + 8) :
    False := by
  let H := (Ioc U V \ A).card
  have hholes : H = V - U - (A ∩ Ioc U V).card := by
    have heq := card_sdiff_add_card_inter (Ioc U V) A
    rw [inter_comm, Nat.card_Ioc] at heq
    unfold H
    omega
  have hb : k * (H + k) ≤ 9 * (H + 9) :=
    Nat.mul_le_mul hk' (Nat.add_le_add_left hk' H)
  have hb' := Nat.mul_le_mul hk' hb
  change 1000 * H ≤ D at hH
  have hl : k * (U + H + k) ≤ n - x := by
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  have hu : n - x + k * (k * (H + k)) ≤ k * V := by omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hholes hl hu
  have hxS : x ∉ S := by
    intro h
    have := mem_Ioc.mp (mem_inter.mp (hS h)).2
    omega
  apply ha (insert x S) (mem_powerset.mpr (insert_subset hx (hS.trans inter_subset_left)))
  rw [sum_insert hxS, hsum]
  omega

/-- Below 6U - D only the first five bands and the low terms remain. -/
theorem final_nine_local {A : Finset ℕ} {n U V D : ℕ}
    (hU : 10 * U = n) (hV : V = n / 9) (ha : Avoids A n)
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    {x : ℕ} (hx : x ∈ A) (hx' : x + D ≤ 6 * U) :
    x ≤ D ∨ (U ≤ x + D ∧ x ≤ V + D) ∨ (2 * U ≤ x + D ∧ x ≤ 2 * V + D) ∨
      (3 * U ≤ x + D ∧ x ≤ 3 * V + D) ∨ (4 * U ≤ x + D ∧ x ≤ 4 * V + D) ∨
      (5 * U ≤ x + D ∧ x ≤ 5 * V + D) := by
  by_contra h
  by_cases h₁ : x ≤ V + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 9) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₂ : x ≤ 2 * V + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 8) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₃ : x ≤ 3 * V + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 7) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₄ : x ≤ 4 * V + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 6) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₅ : x ≤ 5 * V + D
  · exact final_nine_gap ha hD hH hx (by omega) (k := 5) (by decide) (by decide)
      (by omega) (by omega)
  exact final_nine_gap ha hD hH hx (by omega) (k := 4) (by decide) (by decide)
    (by omega) (by omega)

end Erdos361.Reciprocal
