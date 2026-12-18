module

public import Erdos361.ExtremalSet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- Restricting a maximizing set in `[1,n]` loses at most one point for each
integer removed below `n`, since the element `n` itself is already absent. -/
theorem lower_bound_even_endpoint {c : ℚ} (hc : c < 1) {n : ℕ} (hn : 0 < n) (he : Even n) :
    (c - 1 / 2) * n ≤ (maximumSize c n : ℚ) := by
  classical
  let m := ⌊c * n⌋₊
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hmn : m < n := (Nat.floor_lt' hn.ne').mpr (by simpa using mul_lt_mul_of_pos_right hc hnq)
  obtain ⟨A, hA, hav, hcard⟩ := exists_avoiding_set_card n n hn le_rfl
  have hnot : n ∉ A := by
    intro h
    simpa using hav {n} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h))
  let keep := fun i : ℕ => i ≤ m
  have hkeep : A.filter keep ⊆ Finset.Icc 1 m := by
    intro i hi
    obtain ⟨hiA, hile⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hiA)).1, hile⟩
  have hkeepav : Avoids (A.filter keep) n := by
    intro B hB
    exact hav B (Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hB).trans (Finset.filter_subset _ _)))
  have hmax : (A.filter keep).card ≤ maximumSize c n :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hkeep, hkeepav⟩)
  have hdiscard : (A.filter fun i => ¬ keep i) ⊆ Finset.Icc (m + 1) (n - 1) := by
    intro i hi
    obtain ⟨hiA, hin⟩ := Finset.mem_filter.mp hi
    have hlo : ¬ i ≤ m := hin
    have hhi := (Finset.mem_Icc.mp (hA hiA)).2
    have hne : i ≠ n := fun h => hnot (h ▸ hiA)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount := Finset.card_le_card hdiscard
  rw [Nat.card_Icc] at hcount
  have hsplit := A.card_filter_add_card_filter_not keep
  obtain ⟨k, hk⟩ := he
  have htotal : m + 1 ≤ maximumSize c n + k := by omega
  have hrat : (m : ℚ) + 1 ≤ (maximumSize c n : ℚ) + k := by exact_mod_cast htotal
  have hhalf : (n : ℚ) = k + k := by exact_mod_cast hk
  have hfloor : c * n < (m : ℚ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- For an odd target, all even members of the interval may be selected. -/
theorem lower_bound_odd_endpoint {c : ℚ} (hc : 0 ≤ c) {n : ℕ} (ho : Odd n) :
    c * n / 2 - 1 ≤ (maximumSize c n : ℚ) := by
  classical
  let k := ⌊c * n / 2⌋₊
  let A := (Finset.Icc 1 k).image (2 * ·)
  have hk : (k : ℚ) ≤ c * n / 2 := Nat.floor_le (by positivity)
  have hsub : A ⊆ Finset.Icc 1 ⌊c * n⌋₊ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
    push_cast
    have hiq : (i : ℚ) ≤ k := by exact_mod_cast hhi
    linarith
  have hav : Avoids A n := by
    intro B hB hsum
    apply ho.not_two_dvd_nat
    rw [← hsum]
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hB hx)
    exact dvd_mul_right 2 i
  have hcard : A.card = k := by
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => 2 * i) by
      intro i j h
      change 2 * i = 2 * j at h
      omega), Nat.card_Icc]
    omega
  have hmax : A.card ≤ maximumSize c n :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hav⟩)
  have hrat : (k : ℚ) ≤ maximumSize c n := by exact_mod_cast hcard ▸ hmax
  have hfloor : c * n / 2 < (k : ℚ) + 1 := Nat.lt_floor_add_one _
  linarith

end Erdos361
