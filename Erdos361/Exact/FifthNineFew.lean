module

public import Erdos361.Exact.CriticalMultiples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Exceptional labels in the tie modulo nine

Two terms of label seven together with one term of label one,
or three terms of label eight, have the target residue. Through
the quarter cutoff both triples leave room for dense completion.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Three nonmultiples through the quarter cutoff cannot reach
the target class if few multiples are missing. -/
private theorem fifth_nine_no_triple {n N : ℕ} {A B : Finset ℕ}
    (hN : N = 8 * (n / 42) ∨ N = 8 * (n / 42) - 1)
    (ha : Avoids A n) (hh : 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n)
    (hB : ∀ x ∈ B, x ∈ A ∧ x ≤ n / 4 ∧ ¬ 9 ∣ x) (hc : B.card = 3) :
    ¬ 9 ∣ n - (∑ b ∈ B, b) := by
  have hsub : B ⊆ A \ multiplesInInterval N 9 := by
    intro x hx
    obtain ⟨hxA, _, hx9⟩ := hB x hx
    refine Finset.mem_sdiff.mpr ⟨hxA, fun h => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hx9 (dvd_mul_right _ _)
  have hsum : ∑ b ∈ B, b ≤ 3 * (n / 4) := by
    simpa only [smul_eq_mul, hc] using Finset.sum_le_card_nsmul B (fun b => b)
      (n / 4) (fun b hb => (hB b hb).2.1)
  intro hd
  apply forbid_deficit_of_multiples (k := 6) (by decide) ha hsub hd <;> omega

/-- There is at most one term of label seven and at most two
terms of label eight, counting even the terms above the prefix. -/
theorem fifth_nine_few {n N u : ℕ} {A : Finset ℕ}
    (_hd : 420 ∣ n) (h9 : ¬ 9 ∣ n) (_hn : 100000000 ≤ n)
    (hN : N = 8 * (n / 42) ∨ N = 8 * (n / 42) - 1)
    (hu : n ≡ 6 * u [MOD 9]) (ha : Avoids A n)
    (hh : 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n)
    (ht : 6 ≤ (A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000).card) :
    ((A ∩ Finset.Icc 1 (n / 4)).filter fun x =>
      x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]).card ≤ 3 := by
  let C := A ∩ Finset.Icc 1 (n / 4)
  let L (j : ℕ) := C.filter fun x => x ≡ j * u [MOD 9]
  have hmem (x : ℕ) (hx : x ∈ C) : x ∈ A ∧ x ≤ n / 4 := by
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
    exact ⟨hxA, (Finset.mem_Icc.mp hxI).2⟩
  unfold Nat.ModEq at hu
  have h7 : (L 7).card < 2 := by
    by_contra! h
    obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) ht)
    obtain ⟨hxA, hxu, hxhi⟩ := Finset.mem_filter.mp hx
    unfold Nat.ModEq at hxu
    have hmod (y : ℕ) (hy : y ∈ D) : 9 ∣ y + 2 * u := by
      have := (Finset.mem_filter.mp (hD hy)).2
      unfold Nat.ModEq at this
      omega
    have hxD : x ∉ D := fun hy => by
      have := hmod x hy
      omega
    have hsum : 9 ∣ ∑ y ∈ D, (y + 2 * u) := Finset.dvd_sum hmod
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hc] at hsum
    apply fifth_nine_no_triple (B := insert x D) hN ha hh
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨hxA, by omega, by omega⟩
      obtain ⟨hyA, hyhi⟩ := hmem y (Finset.mem_filter.mp (hD hy)).1
      have := hmod y hy
      exact ⟨hyA, hyhi, by omega⟩
    · rw [Finset.card_insert_of_notMem hxD, hc]
    · rw [Finset.sum_insert hxD]
      omega
  have h8 : (L 8).card < 3 := by
    by_contra! h
    obtain ⟨D, hD, hc⟩ := Finset.exists_subset_card_eq h
    have hmod (y : ℕ) (hy : y ∈ D) : 9 ∣ y + u := by
      have := (Finset.mem_filter.mp (hD hy)).2
      unfold Nat.ModEq at this
      omega
    have hsum : 9 ∣ ∑ y ∈ D, (y + u) := Finset.dvd_sum hmod
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hc] at hsum
    apply fifth_nine_no_triple hN ha hh _ hc (by omega)
    intro y hy
    obtain ⟨hyA, hyhi⟩ := hmem y (Finset.mem_filter.mp (hD hy)).1
    have := hmod y hy
    exact ⟨hyA, hyhi, by omega⟩
  have hsub : (C.filter fun x => x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9]) ⊆ L 7 ∪ L 8 := by
    intro x hx
    obtain ⟨hxC, hmod⟩ := Finset.mem_filter.mp hx
    simp only [L, Finset.mem_union, Finset.mem_filter, hxC, true_and]
    exact hmod
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end Erdos361.Reciprocal
