module

public import Erdos361.Exact.CriticalMultiples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Concentration in one residue class modulo seven

A subset of at most three terms cannot have label sum six modulo
seven. This bounds the populations of labels two, three and six
and prevents two of the other labels from both having two terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem seven_small_class {C : Finset ℕ} {n j m : ℕ}
    (hsize : m ≤ 3) (hmod : m * j = 6)
    (hhit : ∀ B ⊆ C, B.card ≤ 3 → ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n) :
    (C.filter (fun x => 7 ∣ x + j * n)).card < m := by
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq h
  apply hhit B (hB.trans (Finset.filter_subset _ _)) (hcard.le.trans hsize)
  have hs : 7 ∣ ∑ b ∈ B, (b + j * n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hB hb)).2)
  rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, ← Nat.mul_assoc, hmod] at hs

/-- If m terms of label j can be chosen, they rule out a term
of a different label k whenever m*j + k is six modulo seven. -/
private theorem seven_exclusion {C : Finset ℕ} {n j k m : ℕ}
    (hsize : m ≤ 2) (hmod : 7 ∣ m * j + k + 1)
    (hsep : ∀ x : ℕ, 7 ∣ x + j * n → ¬ 7 ∣ x + k * n)
    (hhit : ∀ B ⊆ C, B.card ≤ 3 → ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n)
    (h : m ≤ (C.filter (fun x => 7 ∣ x + j * n)).card) :
    (C.filter (fun x => 7 ∣ x + k * n)).card = 0 := by
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq h
  have hs : 7 ∣ ∑ b ∈ B, (b + j * n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hB hb)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, ← Nat.mul_assoc] at hs
  by_contra! hne
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨hxC, hxk⟩ := Finset.mem_filter.mp hx
  have hnot : x ∉ B := fun hxB => hsep x (Finset.mem_filter.mp (hB hxB)).2 hxk
  apply hhit (insert x B) (Finset.insert_subset hxC (hB.trans (Finset.filter_subset _ _)))
    (by rw [Finset.card_insert_of_notMem hnot, hcard]; omega)
  rw [Finset.sum_insert hnot]
  have hmn := dvd_mul_of_dvd_left hmod n
  rw [Nat.succ_mul, Nat.add_mul] at hmn
  omega

theorem seven_label {x n : ℕ} (h7 : ¬ 7 ∣ n) (hx : ¬ 7 ∣ x) :
    7 ∣ x + 1 * n ∨ 7 ∣ x + 2 * n ∨ 7 ∣ x + 3 * n ∨
    7 ∣ x + 4 * n ∨ 7 ∣ x + 5 * n ∨ 7 ∣ x + 6 * n := by
  have h : ∀ a b : Fin 7, a.val ≠ 0 → b.val ≠ 0 →
      7 ∣ a.val + 1 * b.val ∨ 7 ∣ a.val + 2 * b.val ∨
      7 ∣ a.val + 3 * b.val ∨ 7 ∣ a.val + 4 * b.val ∨
      7 ∣ a.val + 5 * b.val ∨ 7 ∣ a.val + 6 * b.val := by decide
  have ht := h ⟨x % 7, Nat.mod_lt _ (by decide)⟩ ⟨n % 7, Nat.mod_lt _ (by decide)⟩
    (mt Nat.dvd_iff_mod_eq_zero.mpr hx) (mt Nat.dvd_iff_mod_eq_zero.mpr h7)
  have he (j : ℕ) : 7 ∣ x % 7 + j * (n % 7) ↔ 7 ∣ x + j * n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
      Nat.add_mod x (j * n), Nat.mul_mod j n, Nat.mul_mod j (n % 7), Nat.mod_mod, Nat.mod_mod]
  exact ht.imp (he 1).mp (Or.imp (he 2).mp (Or.imp (he 3).mp
    (Or.imp (he 4).mp (Or.imp (he 5).mp (he 6).mp))))

/-- All but at most five terms have the same label, either one,
four or five. -/
theorem seven_labels {C : Finset ℕ} {n : ℕ} (h7 : ¬ 7 ∣ n) (hC : ∀ x ∈ C, ¬ 7 ∣ x)
    (hhit : ∀ B ⊆ C, B.card ≤ 3 → ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n) :
    ∃ j : ℕ, (j = 1 ∨ j = 4 ∨ j = 5) ∧
      C.card ≤ (C.filter (fun x => 7 ∣ x + j * n)).card + 5 := by
  let L (j : ℕ) := C.filter (fun x => 7 ∣ x + j * n)
  have h₂ : (L 2).card < 3 := seven_small_class (by decide) rfl hhit
  have h₃ : (L 3).card < 2 := seven_small_class (by decide) rfl hhit
  have h₆ : (L 6).card < 1 := seven_small_class (by decide) rfl hhit
  have hcover : C ⊆ L 1 ∪ (L 2 ∪ (L 3 ∪ (L 4 ∪ (L 5 ∪ L 6)))) := by
    intro x hx
    simp only [L, Finset.mem_union, Finset.mem_filter, hx, true_and]
    exact seven_label h7 (hC x hx)
  have htotal : C.card ≤ (L 1).card + (L 4).card + (L 5).card + 3 := by
    have h := Finset.card_le_card hcover
    have ha := Finset.card_union_le (L 1) (L 2 ∪ (L 3 ∪ (L 4 ∪ (L 5 ∪ L 6))))
    have hb := Finset.card_union_le (L 2) (L 3 ∪ (L 4 ∪ (L 5 ∪ L 6)))
    have hc := Finset.card_union_le (L 3) (L 4 ∪ (L 5 ∪ L 6))
    have hd := Finset.card_union_le (L 4) (L 5 ∪ L 6)
    have he := Finset.card_union_le (L 5) (L 6)
    omega
  by_cases h₁ : 2 ≤ (L 1).card
  · have h₄ : (L 4).card = 0 := seven_exclusion (j := 1) (m := 2)
      (by decide) (by decide) (by intro x; omega) hhit h₁
    have h₅ : (L 5).card = 0 := seven_exclusion (j := 1) (m := 1)
      (by decide) (by decide) (by intro x; omega) hhit (by exact le_trans (by decide) h₁)
    exact ⟨1, Or.inl rfl, show C.card ≤ (L 1).card + 5 by omega⟩
  by_cases h₄ : 2 ≤ (L 4).card
  · have h₅ : (L 5).card = 0 := seven_exclusion (j := 4) (m := 2)
      (by decide) (by decide) (by intro x; omega) hhit h₄
    exact ⟨4, Or.inr (Or.inl rfl), show C.card ≤ (L 4).card + 5 by omega⟩
  exact ⟨5, Or.inr (Or.inr rfl), show C.card ≤ (L 5).card + 5 by omega⟩

end Erdos361.Reciprocal
