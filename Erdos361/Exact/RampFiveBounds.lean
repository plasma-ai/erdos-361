module

public import Erdos361.Exact.RampFiveClass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forcing the lower edge of the second progression

The count alone places four nonmultiples near or below the expected
edge. Three of these and any much smaller nonmultiple would leave a
large deficit divisible by five.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem ramp_five_near {C : Finset ℕ} {n N : ℕ}
    (hl : n / 4 + 20 ≤ N) (hC : C ⊆ Finset.Icc 1 N)
    (hclass : ∀ x ∈ C, 5 ∣ x + n) (hsize : (N + n) / 5 - n / 4 ≤ C.card) :
    4 ≤ (C.filter (· ≤ n / 4 + 20)).card := by
  let T := C.filter (fun x => ¬ x ≤ n / 4 + 20)
  let f (x : ℕ) := (x + n) / 5
  have hmaps : Set.MapsTo f T (Finset.Ioc (n / 4 + 4) ((N + n) / 5)) := by
    intro x hx
    obtain ⟨hxC, hxlo⟩ := Finset.mem_filter.mp hx
    have hd := hclass x hxC
    have hxN := (Finset.mem_Icc.mp (hC hxC)).2
    apply Finset.mem_Ioc.mpr
    unfold f
    omega
  have hinj : Set.InjOn f T := by
    intro x hx y hy heq
    have hx5 := hclass x (Finset.mem_filter.mp hx).1
    have hy5 := hclass y (Finset.mem_filter.mp hy).1
    unfold f at heq
    omega
  have h := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Ioc] at h
  have htotal : (C.filter (· ≤ n / 4 + 20)).card + T.card = C.card :=
    C.card_filter_add_card_filter_not (· ≤ n / 4 + 20)
  omega

/-- A competitive avoiding prefix with sufficiently dense multiples
has only the two permitted labels, and label one starts high enough
for the distinct-sum upper bounds on both sides. -/
theorem ramp_five_bounds {A : Finset ℕ} {n N : ℕ}
    (h5 : ¬ 5 ∣ n) (hl : n / 4 + 20 ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hsize : N / 5 + ((N + n) / 5 - n / 4) + 1 ≤ A.card)
    (hholes : 5000 * ((multiplesInInterval N 5 \ A).card + 10) ≤ min N (n - 3 * N)) :
    ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ 4 * (n / 4) ≤ 4 * x + N) := by
  let C := A \ multiplesInInterval N 5
  have hC : C ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hA
  have hclass : ∀ x ∈ C, 5 ∣ x + n := ramp_five_class h5 hl hA ha (by omega) hholes
  have hcount : (N + n) / 5 - n / 4 ≤ C.card := by
    have h : A.card ≤ C.card + (multiplesInInterval N 5).card :=
      Finset.card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N (by decide)] at h
    omega
  let T := C.filter (· ≤ n / 4 + 20)
  have hnear : 4 ≤ T.card := ramp_five_near hl hC hclass hcount
  intro x hx
  by_cases hd : 5 ∣ x
  · exact Or.inl hd
  have hxC : x ∈ C := by
    refine Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hd (dvd_mul_right _ _)
  refine Or.inr ⟨hclass x hxC, ?_⟩
  by_contra! hlow
  have hpred := Finset.pred_card_le_card_erase (s := T) (a := x)
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (T.erase x).card by omega)
  have hDT := hD.trans (Finset.erase_subset _ _)
  have hnot : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hB : insert x D ⊆ C := Finset.insert_subset hxC (hDT.trans (Finset.filter_subset _ _))
  have hsum : ∑ b ∈ D, b ≤ 3 * (n / 4 + 20) := by
    simpa only [smul_eq_mul, hcard] using Finset.sum_le_card_nsmul D (fun b => b)
      (n / 4 + 20) (fun _ hb => (Finset.mem_filter.mp (hDT hb)).2)
  have hmod : 5 ∣ ∑ b ∈ insert x D, (b + n) :=
    Finset.dvd_sum (fun b hb => hclass b (hB hb))
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_insert_of_notMem hnot, hcard] at hmod
  have hbound : (∑ b ∈ insert x D, b) ≤ x + 3 * (n / 4 + 20) := by
    rw [Finset.sum_insert hnot]
    omega
  apply forbid_deficit_of_multiples (k := 5) (by decide) ha hB <;> omega

end Erdos361.Reciprocal
