module

public import Erdos361.Definitions
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- Changing the upper endpoint increases the maximum by at most the number of
new integers in the interval. This controls the error from approximating `c`. -/
theorem maximumSize_le_of_endpoint_change (c d : ℚ) (n : ℕ) :
    maximumSize d n ≤ maximumSize c n + (⌊d * n⌋₊ - ⌊c * n⌋₊) := by
  classical
  unfold maximumSize
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, havoid⟩ := Finset.mem_filter.mp hA
  have hinterval := Finset.mem_powerset.mp hsub
  let keep := fun i : ℕ => i ≤ ⌊c * n⌋₊
  have hkeep : A.filter keep ⊆ Finset.Icc 1 ⌊c * n⌋₊ := by
    intro i hi
    obtain ⟨hiA, hile⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hinterval hiA)).1, hile⟩
  have hav : Avoids (A.filter keep) n := by
    intro B hB
    exact havoid B (Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hB).trans (Finset.filter_subset _ _)))
  have hdiscard : (A.filter fun i => ¬ keep i) ⊆ Finset.Icc (⌊c * n⌋₊ + 1) ⌊d * n⌋₊ := by
    intro i hi
    obtain ⟨hiA, higt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.lt_of_not_ge higt, (Finset.mem_Icc.mp (hinterval hiA)).2⟩
  rw [← Finset.card_filter_add_card_filter_not keep]
  apply Nat.add_le_add
  · exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hkeep, hav⟩)
  · simpa [Nat.card_Icc] using Finset.card_le_card hdiscard

/-- The change in the maximum is at most the length added to the interval,
with one unit of error from rounding its two endpoints. -/
theorem abs_maximumSize_sub_le {c d : ℚ} (hc : 0 ≤ c) (hd : 0 ≤ d) (n : ℕ) :
    |(maximumSize c n : ℚ) - maximumSize d n| ≤ |c - d| * n + 1 := by
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have ordered (a b : ℚ) (hb : 0 ≤ b) (hab : a ≤ b) :
      |(maximumSize b n : ℚ) - maximumSize a n| ≤ |b - a| * n + 1 := by
    have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right hab hn)
    have hmono : maximumSize a n ≤ maximumSize b n := by
      simpa [Nat.sub_eq_zero_of_le hfloor] using maximumSize_le_of_endpoint_change b a n
    have hbound : (maximumSize b n : ℚ) ≤ maximumSize a n + (⌊b * n⌋₊ - ⌊a * n⌋₊ : ℕ) := by
      exact_mod_cast maximumSize_le_of_endpoint_change a b n
    rw [Nat.cast_sub hfloor] at hbound
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmono)), abs_of_nonneg (sub_nonneg.mpr hab),
      sub_mul]
    linarith [Nat.floor_le (mul_nonneg hb hn), Nat.lt_floor_add_one (a * n)]
  rcases le_total d c with h | h
  · exact ordered d c hc h
  · rw [abs_sub_comm, abs_sub_comm c d]
    exact ordered c d hd h

end Erdos361
