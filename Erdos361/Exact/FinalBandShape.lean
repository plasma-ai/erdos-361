module

public import Erdos361.Exact.CriticalSeparation

/-!
# Confinement to the three bands above 3/7

Write V = n / 7 and U = ⌊n / 8⌋. A term in the gap after band j
can be completed to n by 7 - j distinct terms from the first band.
The margin D accounts for the holes in that band.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem final_band_gap {A : Finset ℕ} {U V D x : ℕ}
    (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (hH : 1000 * (Ioc U V \ A).card ≤ D)
    (hx : x ∈ A) (hout : x ≤ U ∨ V < x) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 7)
    (hlo : k * U + D + x ≤ 7 * V) (hhi : 7 * V + D ≤ k * V + x) :
    False := by
  let H := (Ioc U V \ A).card
  have hholes : H = V - U - (A ∩ Ioc U V).card := by
    have heq := card_sdiff_add_card_inter (Ioc U V) A
    rw [inter_comm, Nat.card_Ioc] at heq
    unfold H
    omega
  have hb : k * (H + k) ≤ 7 * (H + 7) :=
    Nat.mul_le_mul hk' (Nat.add_le_add_left hk' H)
  have hb' := Nat.mul_le_mul hk' hb
  change 1000 * H ≤ D at hH
  have hl : k * (U + H + k) ≤ 7 * V - x := by
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  have hu : 7 * V - x + k * (k * (H + k)) ≤ k * V := by omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum hk hholes hl hu
  have hxS : x ∉ S := by
    intro h
    have := mem_Ioc.mp (mem_inter.mp (hS h)).2
    omega
  apply ha (insert x S) (mem_powerset.mpr (insert_subset hx (hS.trans inter_subset_left)))
  rw [sum_insert hxS, hsum]
  omega

/-- Every term at least D below 4U lies within D of zero or a band. -/
theorem final_band_local_term {A : Finset ℕ} {U V r D : ℕ}
    (hn : 7 * V = 8 * U + r) (ha : Avoids A (7 * V)) (hD : 1200 ≤ D)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) {x : ℕ} (hx : x ∈ A) (hhalf : x + D ≤ 4 * U) :
    x ≤ D ∨ (U ≤ x + D ∧ x ≤ V + D) ∨ (2 * U ≤ x + D ∧ x ≤ 2 * V + D) ∨
      (3 * U ≤ x + D ∧ x ≤ 3 * V + D) := by
  by_contra h
  by_cases h₁ : x ≤ V + D
  · exact final_band_gap ha hD hH hx (by omega) (k := 7) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₂ : x ≤ 2 * V + D
  · exact final_band_gap ha hD hH hx (by omega) (k := 6) (by decide) (by decide)
      (by omega) (by omega)
  by_cases h₃ : x ≤ 3 * V + D
  · exact final_band_gap ha hD hH hx (by omega) (k := 5) (by decide) (by decide)
      (by omega) (by omega)
  exact final_band_gap ha hD hH hx (by omega) (k := 4) (by decide) (by decide)
    (by omega) (by omega)

/-- Confinement of the positive prefix to the four enlarged intervals. -/
theorem final_band_local {n N D : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hA : A ⊆ Icc 1 N) (hN : N + D ≤ 4 * (n / 8)) (ha : Avoids A n)
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc (n / 8) (n / 7) \ A).card ≤ D) :
    ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (n / 8 - D) (n / 7 + D) ∨
      x ∈ Icc (2 * (n / 8) - D) (2 * (n / 7) + D) ∨
      x ∈ Icc (3 * (n / 8) - D) (3 * (n / 7) + D) := by
  have h7 : 7 * (n / 7) = n := Nat.mul_div_cancel' ((by decide : 7 ∣ 420).trans hd)
  have hn : 7 * (n / 7) = 8 * (n / 8) + n % 8 := by omega
  rw [← h7] at ha
  intro x hx
  have hx' := mem_Icc.mp (hA hx)
  have := final_band_local_term hn ha hD hH hx (by omega)
  simp only [mem_Icc]
  omega

/-- Once the prefix has size at least 3n/28, the surplus sites in
the enlarged intervals pay for all holes in the other two bands. -/
theorem final_band_dense {n N D : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hA : A ⊆ Icc 1 N) (hN : N + D ≤ 4 * (n / 8)) (ha : Avoids A n)
    (hD : 1200 ≤ D) (hH : 1000 * (Ioc (n / 8) (n / 7) \ A).card ≤ D)
    (hsize : 3 * n / 28 ≤ A.card) :
    (Ioc (2 * (n / 8)) (2 * (n / 7)) \ A).card ≤ 8 * D ∧
      (Ioc (3 * (n / 8)) (3 * (n / 7)) \ A).card ≤ 8 * D := by
  let U := n / 8
  let V := n / 7
  let B₁ := Icc (U - D) (V + D)
  let B₂ := Icc (2 * U - D) (2 * V + D)
  let B₃ := Icc (3 * U - D) (3 * V + D)
  let B := Icc 1 D ∪ B₁ ∪ B₂ ∪ B₃
  have hsub : A ⊆ B := by
    intro x hx
    have h := final_band_local hd hA hN ha hD hH x hx
    simpa only [B, B₁, B₂, B₃, U, V, mem_union, or_assoc] using h
  have hcount : B.card ≤ 6 * (V - U) + 7 * D + 3 := by
    have h₁ := card_union_le (Icc 1 D) B₁
    have h₂ := card_union_le (Icc 1 D ∪ B₁) B₂
    have h₃ := card_union_le (Icc 1 D ∪ B₁ ∪ B₂) B₃
    unfold B B₁ B₂ B₃
    simp only [B₁, B₂, B₃, Nat.card_Icc] at h₁ h₂ h₃
    omega
  have hholes : (B \ A).card ≤ 8 * D := by
    rw [card_sdiff_of_subset hsub]
    unfold U V at hcount
    omega
  constructor
  · apply le_trans (card_le_card _) hholes
    intro x hx
    obtain ⟨h, hxA⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ ?_), hxA⟩
    have := mem_Ioc.mp h
    unfold B₂ U V
    exact mem_Icc.mpr (by omega)
  · apply le_trans (card_le_card _) hholes
    intro x hx
    obtain ⟨h, hxA⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_union_right _ ?_, hxA⟩
    have := mem_Ioc.mp h
    unfold B₃ U V
    exact mem_Icc.mpr (by omega)

end Erdos361.Reciprocal
