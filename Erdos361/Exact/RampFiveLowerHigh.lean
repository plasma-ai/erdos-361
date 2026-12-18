module

public import Erdos361.Exact.RampFiveLower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A complementary construction for the prime ramp modulo five

The prefix takes the multiples of five and the progression starting at
n / 4. Fill every complementary pair by its lower member if it belongs
to one of those classes, and by its upper member otherwise.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A sum through the midpoint uses at most one nonmultiple, so the
complement of any chosen upper member is impossible. -/
private theorem ramp_five_high_avoids {n : ℕ} {A : Finset ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hA : ∀ x ∈ A, 5 ∣ x ∨ (5 ∣ x + n ∧ n / 4 ≤ x) ∨
      (n ≤ 2 * x ∧ ¬ 5 ∣ n - x ∧ ¬ 5 ∣ n - x + n)) :
    Avoids A n := by
  intro B hB hsum
  have hBA := Finset.mem_powerset.mp hB
  by_cases h : ∃ x ∈ B, n ≤ 2 * x ∧ ¬ 5 ∣ n - x ∧ ¬ 5 ∣ n - x + n
  · obtain ⟨x, hx, hx2, hx5, hx5'⟩ := h
    have hrest : (∑ y ∈ B.erase x, y) = n - x := by
      have := (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
      omega
    have hlo (y : ℕ) (hy : y ∈ B.erase x) (hy5 : ¬ 5 ∣ y) : 5 ∣ y + n ∧ n / 4 ≤ y := by
      obtain ⟨hne, hyB⟩ := Finset.mem_erase.mp hy
      have hle : y ≤ ∑ z ∈ B.erase x, z :=
        Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
      exact ((hA y (hBA hyB)).resolve_left hy5).resolve_right (fun hu => by omega)
    obtain ⟨y, hy, hy5⟩ : ∃ y ∈ B.erase x, ¬ 5 ∣ y := by
      by_contra! hm
      exact hx5 (hrest ▸ Finset.dvd_sum hm)
    obtain ⟨hyn, hyu⟩ := hlo y hy hy5
    have hyrest := (Finset.sum_erase_add _ (fun z => z) hy).trans hrest
    apply hx5'
    rw [← hyrest, Nat.add_assoc]
    apply dvd_add _ hyn
    apply Finset.dvd_sum
    intro z hz
    by_contra hz5
    obtain ⟨hne, hzB⟩ := Finset.mem_erase.mp hz
    have hzu := (hlo z hzB hz5).2
    have hle : z ≤ ∑ w ∈ (B.erase x).erase y, w :=
      Finset.single_le_sum (f := fun w => w) (fun _ _ => Nat.zero_le _) hz
    omega
  · have hav : Avoids B n := by
      apply ramp_five_avoids h12 h5
      intro x hx hx5
      obtain ⟨hxn, hxu⟩ := ((hA x (hBA hx)).resolve_left hx5).resolve_right
        (fun hu => h ⟨x, hx, hu⟩)
      obtain ⟨i, hi⟩ := (show 5 ∣ x - n / 4 by omega)
      exact ⟨hxn, i + 1, by omega⟩
    exact hav B (Finset.mem_powerset.mpr (Finset.Subset.refl _)) hsum

/-- The prefix and a choice from each pair attain the reflected count. -/
theorem ramp_five_lower_high_of_half {n N : ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 2 * N < n) :
    n / 2 - N + (N / 5 + ((N + n) / 5 - n / 4)) + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  let M := multiplesInInterval N 5
  let R := (Finset.range ((N + n) / 5 - n / 4 + 1)).image fun i => n / 4 + 5 * i
  let Y := Finset.Ioc N (n / 2)
  let pick (y : ℕ) := if 5 ∣ y ∨ 5 ∣ y + n then y else n - y
  let A := Y.image pick ∪ (M ∪ R)
  have hm (x : ℕ) (hx : x ∈ M) : 5 ∣ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact dvd_mul_right 5 i
  have hr (x : ℕ) (hx : x ∈ R) : x ∈ Finset.Icc 1 N ∧ 5 ∣ x + n ∧ n / 4 ≤ x := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp hi
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  have hsub : M ∪ R ⊆ Finset.Icc 1 N :=
    Finset.union_subset (multiplesInInterval_subset N (by decide)) (fun _ hx => (hr _ hx).1)
  have hd : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := hm x hx
    have h2 := (hr x hy).2.1
    omega
  have hpick (y : ℕ) (hy : y ∈ Y) : N < pick y ∧ pick y ≤ n - N - 1 ∧
      min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2.2, ← (hpick y hy).2.2, he]
  have hd' : Disjoint (Y.image pick) (M ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hyY).1.not_ge (Finset.mem_Icc.mp (hsub hy)).2
  have hsize : A.card = n / 2 - N + (N / 5 + ((N + n) / 5 - n / 4)) + 1 := by
    have hinj' : Function.Injective (fun i : ℕ => n / 4 + 5 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_union_of_disjoint hd', Finset.card_image_of_injOn hinj, Nat.card_Ioc,
      Finset.card_union_of_disjoint hd, show M.card = N / 5 from
      multiplesInInterval_card N (by decide), Finset.card_image_of_injective _ hinj',
      Finset.card_range, Nat.add_assoc, Nat.add_assoc]
  have hA : A ⊆ Finset.Icc 1 (n - N - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo, hhi, _⟩ := hpick y hy
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    · obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub h)
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  rw [← hsize]
  apply le_intervalMaximumSize hA
  apply ramp_five_high_avoids h12 h5
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
    unfold pick
    split <;> omega
  · rcases Finset.mem_union.mp h with hm' | hr'
    · exact Or.inl (hm x hm')
    · exact Or.inr (Or.inl (hr x hr').2)

/-- Specialization to the interval below one third. -/
theorem ramp_five_lower_high {n N : ℕ} (h12 : 12 ∣ n) (h5 : ¬ 5 ∣ n)
    (hl : n / 4 + 20 ≤ N) (hu : 3 * N < n) :
    n / 2 - N + (N / 5 + ((N + n) / 5 - n / 4)) + 1 ≤ intervalMaximumSize (n - N - 1) n :=
  ramp_five_lower_high_of_half h12 h5 hl (by omega)

end Erdos361.Reciprocal
