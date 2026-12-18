module

public import Erdos361.Exact.CriticalMultiples
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forcing one residue class on the ramp modulo five

Any sum of at most three nonmultiples in the target class would
leave a deficit that can be filled by distinct multiples. This
excludes all classes except −n once there are five nonmultiples.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem ramp_five_small_class {C : Finset ℕ} {n j m : ℕ}
    (hsize : m ≤ 3) (hmod : 5 ∣ m * j + 1)
    (hhit : ∀ B ⊆ C, B.card ≤ 3 → ¬ 5 ∣ (∑ b ∈ B, b) + 4 * n) :
    (C.filter (fun x => 5 ∣ x + j * n)).card < m := by
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq h
  apply hhit B (hB.trans (Finset.filter_subset _ _)) (hcard.le.trans hsize)
  have hs : 5 ∣ ∑ b ∈ B, (b + j * n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hB hb)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, ← Nat.mul_assoc] at hs
  have hmn := dvd_mul_of_dvd_left hmod n
  rw [Nat.succ_mul] at hmn
  omega

theorem ramp_five_label {x n : ℕ} (h5 : ¬ 5 ∣ n) (hx : ¬ 5 ∣ x) :
    5 ∣ x + 1 * n ∨ 5 ∣ x + 2 * n ∨ 5 ∣ x + 3 * n ∨ 5 ∣ x + 4 * n := by
  have h : ∀ a b : Fin 5, a.val ≠ 0 → b.val ≠ 0 →
      5 ∣ a.val + 1 * b.val ∨ 5 ∣ a.val + 2 * b.val ∨
      5 ∣ a.val + 3 * b.val ∨ 5 ∣ a.val + 4 * b.val := by decide
  have ht := h ⟨x % 5, Nat.mod_lt _ (by decide)⟩ ⟨n % 5, Nat.mod_lt _ (by decide)⟩
    (mt Nat.dvd_iff_mod_eq_zero.mpr hx) (mt Nat.dvd_iff_mod_eq_zero.mpr h5)
  have he (j : ℕ) : 5 ∣ x % 5 + j * (n % 5) ↔ 5 ∣ x + j * n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
      Nat.add_mod x (j * n), Nat.mul_mod j n, Nat.mul_mod j (n % 5), Nat.mod_mod, Nat.mod_mod]
  exact ht.imp (he 1).mp (Or.imp (he 2).mp (Or.imp (he 3).mp (he 4).mp))

/-- Five exceptional terms with no hit by up to three of them
must all have label one. -/
theorem ramp_five_labels {C : Finset ℕ} {n : ℕ}
    (h5 : ¬ 5 ∣ n) (hC : ∀ x ∈ C, ¬ 5 ∣ x) (hsize : 5 ≤ C.card)
    (hhit : ∀ B ⊆ C, B.card ≤ 3 → ¬ 5 ∣ (∑ b ∈ B, b) + 4 * n) :
    ∀ x ∈ C, 5 ∣ x + n := by
  let L (j : ℕ) := C.filter (fun x => 5 ∣ x + j * n)
  have h₂ : (L 2).card < 2 := ramp_five_small_class (by decide) (by decide) hhit
  have h₃ : (L 3).card < 3 := ramp_five_small_class (by decide) (by decide) hhit
  have h₄ : (L 4).card < 1 := ramp_five_small_class (by decide) (by decide) hhit
  have hcover : C ⊆ L 1 ∪ (L 2 ∪ (L 3 ∪ L 4)) := by
    intro x hx
    have hx5 := hC x hx
    simp only [L, Finset.mem_union, Finset.mem_filter, hx, true_and]
    exact ramp_five_label h5 hx5
  have h₁ : 2 ≤ (L 1).card := by
    have h := Finset.card_le_card hcover
    have ha := Finset.card_union_le (L 1) (L 2 ∪ (L 3 ∪ L 4))
    have hb := Finset.card_union_le (L 2) (L 3 ∪ L 4)
    have hc := Finset.card_union_le (L 3) (L 4)
    omega
  intro x hx
  by_contra h
  have hx4 := hhit {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
  rw [Finset.sum_singleton] at hx4
  have hx5 := hC x hx
  have hlabel : 5 ∣ x + 2 * n ∨ 5 ∣ x + 3 * n := by
    have hcases := ramp_five_label h5 hx5
    rw [one_mul] at hcases
    exact (hcases.resolve_left h).imp_right (fun hv => hv.resolve_right hx4)
  obtain ⟨m, hm, hxm⟩ : ∃ m : ℕ, m ≤ 2 ∧ 5 ∣ x + (4 - m) * n := by
    rcases hlabel with h2 | h3
    · exact ⟨2, by decide, h2⟩
    · exact ⟨1, by decide, h3⟩
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (hm.trans h₁)
  have hnot : x ∉ D := fun hmem => h (by simpa using (Finset.mem_filter.mp (hD hmem)).2)
  have hs : 5 ∣ ∑ b ∈ D, (b + 1 * n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hD hb)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, one_mul] at hs
  apply hhit (insert x D) (Finset.insert_subset hx (hD.trans (Finset.filter_subset _ _)))
    (by rw [Finset.card_insert_of_notMem hnot]; omega)
  rw [Finset.sum_insert hnot]
  have hmul : (4 - m) * n + m * n = 4 * n := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Dense multiples force every exceptional term into the label-one
class. The count hypothesis is used only to guarantee five exceptions. -/
theorem ramp_five_class {A : Finset ℕ} {n N : ℕ}
    (h5 : ¬ 5 ∣ n) (hl : n / 4 + 20 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n) (hsize : N / 5 + 5 ≤ A.card)
    (hholes : 5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ min N (n - 3 * N)) :
    ∀ x ∈ A \ multiplesInInterval N 5, 5 ∣ x + n := by
  let C := A \ multiplesInInterval N 5
  have hC (x : ℕ) (hx : x ∈ C) : ¬ 5 ∣ x := by
    intro h
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (hA hmem)
    exact hnot (Finset.mem_image.mpr ⟨x / 5, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hpos h) (by decide), Nat.div_le_div_right hle⟩,
      Nat.mul_div_cancel' h⟩)
  have hcount : 5 ≤ C.card := by
    have h : A.card ≤ C.card + (multiplesInInterval N 5).card :=
      Finset.card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N (by decide)] at h
    omega
  apply ramp_five_labels h5 hC hcount
  intro B hB hcard hmod
  have hsum : ∑ b ∈ B, b ≤ 3 * N := by
    apply le_trans _ (Nat.mul_le_mul_right N hcard)
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) N
      (fun _ hb => (Finset.mem_Icc.mp (hA (Finset.mem_sdiff.mp (hB hb)).1)).2)
  apply forbid_deficit_of_multiples (k := 5) (by decide) ha hB <;> omega

end Erdos361.Reciprocal
