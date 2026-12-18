module

public import Erdos361.Exact.RampFiveClass
import Erdos361.Exact.MixedNear
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two dense progressions beyond one third

In the longer prefix a sum of three arbitrary terms can exceed the
target. For a given nonmultiple use only the terms near n / 4 to
hit the required residue. Four nearby terms suffice for this test.
The bound 26/55 leaves room above the transition at 17/36 while
keeping two exceptional terms beyond the prefix.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Restrict the second progression to the reciprocal cutoff, where
the near-term estimate supplies four representatives. -/
private theorem ramp_past_near {A : Finset ℕ} {n N : ℕ}
    (h6 : 6 ∣ n) (hl : n / 3 ≤ N) (hu : 55 * N ≤ 26 * n)
    (hshort : 5000 * ((((Finset.Ioc (n / 4) N).filter (fun x => 5 ∣ x + n)) \ A).card + 10) ≤ N) :
    4 ≤ (A.filter (fun x => 5 ∣ x + n ∧ 128 * x ≤ 32 * n + n / 3)).card := by
  have hsub : ((Finset.Ioc (n / 4) (n / 3)).filter (fun x => 5 ∣ x + n)) \ A ⊆
      ((Finset.Ioc (n / 4) N).filter (fun x => 5 ∣ x + n)) \ A := by
    apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
    intro x hx
    obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.Ioc_subset_Ioc le_rfl hl hmem, hd⟩
  have hcard := Finset.card_le_card hsub
  exact mixed_near (k := 3) (N := n / 3) (n := n) (by decide) (by omega) rfl (by
    norm_num
    omega)

/-- Every exceptional term lies in label one, and adding two such
terms gives a sum beyond the end of the prefix. -/
theorem ramp_five_past_of_near {A : Finset ℕ} {n N : ℕ}
    (h5 : ¬ 5 ∣ n) (hl : n / 3 ≤ N) (hu : 55 * N ≤ 26 * n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hholes : 5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ N)
    (hnear : 4 ≤ (A.filter (fun x => 5 ∣ x + n ∧ 128 * x ≤ 32 * n + n / 3)).card) :
    ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N ∧ N < 2 * x + 1) := by
  let T := A.filter (fun x => 5 ∣ x + n ∧ 128 * x ≤ 32 * n + n / 3)
  change 4 ≤ T.card at hnear
  intro x hx
  by_cases hd : 5 ∣ x
  · exact Or.inl hd
  have hxN := (Finset.mem_Icc.mp (hA hx)).2
  obtain ⟨j, hj, hmod⟩ : ∃ j : ℕ, j ≤ 3 ∧ 5 ∣ x + (4 - j) * n := by
    rcases ramp_five_label h5 hd with h | h | h | h
    · exact ⟨3, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨0, by decide, h⟩
  have hpred := Finset.pred_card_le_card_erase (s := T) (a := x)
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (show j ≤ (T.erase x).card by omega)
  have hDT := hD.trans (Finset.erase_subset _ _)
  have hnot : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hB : insert x D ⊆ A \ multiplesInInterval N 5 := by
    intro y hy
    have h : y ∈ A ∧ ¬ 5 ∣ y := by
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨hx, hd⟩
      · obtain ⟨hyA, hy5, _⟩ := Finset.mem_filter.mp (hDT h)
        exact ⟨hyA, by omega⟩
    refine Finset.mem_sdiff.mpr ⟨h.1, fun hm => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact h.2 (dvd_mul_right _ _)
  have hs : 5 ∣ ∑ b ∈ D, (b + n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hDT hb)).2.1)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hs
  have hmod' : 5 ∣ n - (∑ b ∈ insert x D, b) := by
    have hmul : (4 - j) * n + j * n = 4 * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_insert hnot]
    omega
  have hgap : n < x + (∑ b ∈ D, b) +
      5 * (5 * (2 * ((multiplesInInterval N 5 \ A).card + 2 * 5) + 3)) := by
    by_contra! h
    apply forbid_deficit_of_multiples (k := 5) (by decide) ha hB hmod'
    · rw [Finset.sum_insert hnot]
      exact Nat.le_sub_of_add_le' h
    · clear * - hl hholes
      omega
    · rw [Finset.sum_insert hnot]
      exact (Nat.le_add_right _ _).trans h
  have hsum := Finset.sum_le_sum (fun b hb => (Finset.mem_filter.mp (hDT hb)).2.2)
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcard] at hsum
  have he : j = 3 := by
    by_contra hne
    have := Nat.mul_le_mul_right (32 * n + n / 3) (show j ≤ 2 by omega)
    omega
  rw [he] at hmod hsum
  clear * - hgap hmod hsum hholes hu hl
  exact Or.inr ⟨by simpa using hmod, by omega, by omega⟩

/-- Missing few sites of both progressions supplies the four terms. -/
theorem ramp_five_past {A : Finset ℕ} {n N : ℕ}
    (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n) (hl : n / 3 ≤ N) (hu : 55 * N ≤ 26 * n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hholes : 5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ N)
    (hshort : 5000 * ((((Finset.Ioc (n / 4) N).filter (fun x => 5 ∣ x + n)) \ A).card + 10) ≤ N) :
    ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + N ∧ N < 2 * x + 1) :=
  ramp_five_past_of_near h5 hl hu hA ha hholes (ramp_past_near h6 hl hu hshort)

end Erdos361.Reciprocal
