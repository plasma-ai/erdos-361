module

public import Erdos361.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- In the interval from `⌊n/3⌋` to `⌊n/2⌋`, any two distinct elements sum to
less than `n`, and any three distinct elements already sum to more than `n`. -/
theorem lower_bound_middle_third {c : ℚ} (hc : 0 ≤ c) {n : ℕ} (hn : 3 ≤ n) :
    (min c (1 / 2) - 1 / 3) * n ≤ (maximumSize c n : ℚ) := by
  classical
  let m := ⌊min c (1 / 2) * n⌋₊
  let A := Finset.Icc (n / 3) m
  have hnq : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hcq : (0 : ℚ) ≤ min c (1 / 2) := le_min hc (by norm_num)
  have hm : 2 * m ≤ n := by
    have hf : (m : ℚ) ≤ min c (1 / 2) * n := Nat.floor_le (mul_nonneg hcq hnq)
    have hh := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2)) hnq
    exact_mod_cast (show 2 * (m : ℚ) ≤ n by linarith)
  have hsub : A ⊆ Finset.Icc 1 ⌊c * n⌋₊ := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, hhi.trans (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (min_le_left c (1 / 2)) hnq))⟩
  have hav : Avoids A n := by
    intro B hB hsum
    have hbounds (x : ℕ) (hx : x ∈ B) : n / 3 ≤ x ∧ x ≤ m :=
      Finset.mem_Icc.mp (Finset.mem_powerset.mp hB hx)
    by_cases hthree : 2 < B.card
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hthree
      have htriple : ({x, y, z} : Finset ℕ) ⊆ B :=
        Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
      have hle := Finset.sum_le_sum_of_subset (f := id) htriple
      simp [hxy, hxz, hyz, hsum] at hle
      have := (hbounds x hx).1
      have := (hbounds y hy).1
      have := (hbounds z hz).1
      omega
    · by_cases htwo : B.card = 2
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp htwo
        have := (hbounds x (by simp)).2
        have := (hbounds y (by simp)).2
        simp [hxy] at hsum
        omega
      · by_cases hone : B.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hone
          have := (hbounds x (by simp)).2
          simp at hsum
          omega
        · obtain rfl := Finset.card_eq_zero.mp (show B.card = 0 by omega)
          simp at hsum
          omega
  have hmax : A.card ≤ maximumSize c n := Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hav⟩)
  rw [Nat.card_Icc] at hmax
  have hcard : m + 1 ≤ maximumSize c n + n / 3 := by omega
  have hrat : (m : ℚ) + 1 ≤ (maximumSize c n : ℚ) + ((n / 3 : ℕ) : ℚ) := by exact_mod_cast hcard
  have hthird : 3 * ((n / 3 : ℕ) : ℚ) ≤ n := by exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
  have hround : min c (1 / 2) * n < (m : ℚ) + 1 := Nat.lt_floor_add_one _
  linarith

end Erdos361
