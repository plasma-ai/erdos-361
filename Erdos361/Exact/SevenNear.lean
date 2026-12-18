module

public import Erdos361.Exact.CriticalMultiples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Six small terms in the most frequent class modulo seven

A class containing all but five nonmultiples has at least six terms
at or below n / 6 + 126. The dense multiples forbid a sum of these
terms in the target class with a deficit of at least n / 1000.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Indexing the selected terms above the given threshold bounds
their count in any label j. -/
theorem seven_near {C : Finset ℕ} {n N : ℕ} (j : ℕ)
    (hlo : 20 * n ≤ 100 * N) (hn : 100000 ≤ n) (hC : C ⊆ Finset.Icc 1 N)
    (hsize : (N + n) / 7 - n / 6 ≤ C.card)
    (hmajor : C.card ≤ (C.filter fun x => 7 ∣ x + j * n).card + 5) :
    6 ≤ ((C.filter fun x => 7 ∣ x + j * n).filter (· ≤ n / 6 + 126)).card := by
  let D := C.filter fun x => 7 ∣ x + j * n
  let T := D.filter (fun x => ¬ x ≤ n / 6 + 126)
  let f (x : ℕ) := (x + j * n) / 7
  have hmaps : Set.MapsTo f T (Finset.Ioc ((n / 6 + 126 + j * n) / 7) ((N + j * n) / 7)) := by
    intro x hx
    obtain ⟨hxD, hxlo⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxC, hd⟩ := Finset.mem_filter.mp hxD
    have hxN := (Finset.mem_Icc.mp (hC hxC)).2
    apply Finset.mem_Ioc.mpr
    unfold f
    omega
  have hinj : Set.InjOn f T := by
    intro x hx y hy heq
    have hx7 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hy7 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    unfold f at heq
    omega
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Ioc] at h
  have htotal : (D.filter (· ≤ n / 6 + 126)).card + T.card = D.card :=
    D.card_filter_add_card_filter_not (· ≤ n / 6 + 126)
  change C.card ≤ D.card + 5 at hmajor
  change 6 ≤ (D.filter (· ≤ n / 6 + 126)).card
  omega

/-- Any sum with the target residue and a linear deficit can be
completed using distinct multiples of seven from the prefix. -/
theorem seven_forbid {A B : Finset ℕ} {n N : ℕ}
    (hlo : 20 * n ≤ 100 * N) (ha : Avoids A n)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n)
    (hB : B ⊆ A \ multiplesInInterval N 7) (hsum : 1000 * (∑ b ∈ B, b) ≤ 999 * n) :
    ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n := by
  intro hd
  apply forbid_deficit_of_multiples (k := 6) (by decide) ha hB <;> omega

/-- Labels four and five reach the target in respectively five and
four terms. The count near the threshold therefore forces label one. -/
theorem seven_major_one {C : Finset ℕ} {n j : ℕ} (hn : 100000 ≤ n)
    (hj : j = 1 ∨ j = 4 ∨ j = 5)
    (hnear : 6 ≤ ((C.filter fun x => 7 ∣ x + j * n).filter (· ≤ n / 6 + 126)).card)
    (hhit : ∀ B ⊆ C, 1000 * (∑ b ∈ B, b) ≤ 999 * n → ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n) :
    j = 1 := by
  by_contra h
  obtain ⟨m, hm, hprod⟩ : ∃ m : ℕ, m ≤ 5 ∧ m * j = 20 := by
    rcases hj.resolve_left h with rfl | rfl
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (hm.trans ((by decide : 5 ≤ 6).trans hnear))
  have hsub := hB.trans (Finset.filter_subset _ _)
  have hs : 7 ∣ ∑ b ∈ B, (b + j * n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hsub hb)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, ← Nat.mul_assoc, hprod] at hs
  have hbound : (∑ b ∈ B, b) ≤ 5 * (n / 6 + 126) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (hcard.le.trans hm))
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b)
      (n / 6 + 126) (fun _ hb => (Finset.mem_filter.mp (hB hb)).2)
  exact hhit B (hsub.trans (Finset.filter_subset _ _)) (by omega) (by omega)

end Erdos361.Reciprocal
