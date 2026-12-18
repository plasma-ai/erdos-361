module

public import Erdos361.Exact.SevenMoreFinite
public import Erdos361.Exact.SevenMoreCompare
public import Erdos361.Exact.HalfMiddleTail
import Erdos361.Exact.SevenNear
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Comparing the two shapes near 11/24

The same prefix classification gives both maxima. At the two fixed
floor cutoffs the interval counts suffice, even though the reflected
prefix can be one site shorter than the lower cutoff.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem seven_more_nondivisor {A : Finset ℕ} {N n : ℕ}
    (hl : 4 * n < 9 * N) (ha : Avoids A n)
    (hd : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    ¬ 7 ∣ n := by
  have h := seven_forbid (by omega : 20 * n ≤ 100 * N) ha hd
    (empty_subset _) (by rw [sum_empty]; omega)
  rw [sum_empty] at h
  omega

/-- Use the two maxima when the order-seven construction is
available and the interval entries alone on multiples of seven. -/
theorem seven_more_join {n N : ℕ} (h6 : 6 ∣ n) (hn : 60 ≤ n)
    (hl : 4 * n < 9 * N) (hu : 100 * (N + 1) ≤ 49 * n) (hc : HalfMiddleControl N n) :
    let low := N - n / 3 + 1 + triangularInverse (n - 2 * N)
    let high := n / 6 + 1
    intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenMoreCount N n + 2) low) ∧
    intervalMaximumSize (n - N - 1) n =
      (if 7 ∣ n then high else max (n / 2 - N + sevenMoreCount N n + 1) high) := by
  let low := N - n / 3 + 1 + triangularInverse (n - 2 * N)
  let high := n / 6 + 1
  have hlow : low ≤ intervalMaximumSize N n := half_middle_lower h6 hl (by omega)
  have hhigh : high ≤ intervalMaximumSize (n - N - 1) n := half_middle_lower_high h6 hl (by omega)
  have hlo : 7 * n ≤ 20 * N := by omega
  have hramp (h7 : ¬ 7 ∣ n) := seven_more_lower (N := N) h6 h7 hn (by omega) (by omega)
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) ?_
    · intro A hA ha
      have hb : low ≤ (if 7 ∣ n then low else max (sevenMoreCount N n + 2) low) := by
        split
        · exact le_rfl
        · exact le_max_right _ _
      by_cases hs : A.card ≤ low
      · exact hs.trans hb
      rcases hc A hA ha (by unfold low at hs; omega) with h | h
      · exact (half_middle_upper h6 (by omega) hA ha h).trans hb
      · have h7 := seven_more_nondivisor hl ha h
        rw [ite_eq_right h7]
        by_cases hx : A.card ≤ sevenMoreCount N n + 2
        · exact le_max_of_le_left hx
        exact le_max_of_le_left (seven_more_low_of_dense h6 hlo hu hA ha (by omega) h).2
    · split
      · exact hlow
      · rename_i h7
        exact max_le (hramp h7).1 hlow
  · refine le_antisymm (intervalMaximumSize_le ?_) ?_
    · intro A hA ha
      have hb : high ≤
          (if 7 ∣ n then high else max (n / 2 - N + sevenMoreCount N n + 1) high) := by
        split
        · exact le_rfl
        · exact le_max_right _ _
      by_cases hs : A.card ≤ high
      · exact hs.trans hb
      have hp := outer_pairs (N := N) (by omega) hA ha
      have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
        ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
      rcases hc _ inter_subset_right hav (by unfold high at hs; omega) with h | h
      · exact (half_middle_upper_high h6 (by omega) hA ha (h.mono inter_subset_left)).trans hb
      · have h7 := seven_more_nondivisor hl hav h
        rw [ite_eq_right h7]
        by_cases hx : A.card ≤ n / 2 - N + sevenMoreCount N n + 1
        · exact le_max_of_le_left hx
        exact le_max_of_le_left (seven_more_high_of_dense h6 hlo hu hA ha (by omega) h).2
    · split
      · exact hhigh
      · rename_i h7
        exact max_le (hramp h7).2 hhigh

/-- One integer result for the two endpoint conventions. -/
theorem seven_more_join_fixed {n N : ℕ} (h6 : 6 ∣ n) (hn : 1000 ≤ n)
    (hl : 11 * n ≤ 24 * (N + 1)) (hu : 24 * N ≤ 11 * n) (hc : HalfMiddleControl N n) :
    intervalMaximumSize N n = N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      intervalMaximumSize (n - N - 1) n = n / 6 + 1 := by
  obtain ⟨hlow, hhigh⟩ := seven_more_compare h6 (by omega) hl hu
  simpa only [max_eq_right hlow.le, max_eq_right hhigh, ite_self] using
    seven_more_join h6 (by omega) (by omega) (by omega) hc

/-- The ordinary floor cutoffs at 11/24 and 13/24. -/
theorem seven_more_join_real {n : ℕ} (h6 : 6 ∣ n) (hn : 1000 ≤ n)
    (hc : HalfMiddleControl (11 * n / 24) n)
    (hc' : HalfMiddleControl (n - 13 * n / 24 - 1) n) :
    maximumSizeReal (11 / 24) n =
      11 * n / 24 - n / 3 + 1 + triangularInverse (n - 2 * (11 * n / 24)) ∧
    maximumSizeReal (13 / 24) n = n / 6 + 1 := by
  have hl : ⌊(11 : ℝ) / 24 * n⌋₊ = 11 * n / 24 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (11 * n) 24
  have hu : ⌊(13 : ℝ) / 24 * n⌋₊ = 13 * n / 24 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (13 * n) 24
  have hlow := (seven_more_join_fixed h6 hn (by omega) (by omega) hc).1
  have hhigh := (seven_more_join_fixed h6 hn (by omega) (by omega) hc').2
  rw [show n - (n - 13 * n / 24 - 1) - 1 = 13 * n / 24 by omega] at hhigh
  change intervalMaximumSize ⌊(11 : ℝ) / 24 * n⌋₊ n = _ ∧
    intervalMaximumSize ⌊(13 : ℝ) / 24 * n⌋₊ n = _
  rw [hl, hu]
  exact ⟨hlow, hhigh⟩

end Erdos361.Reciprocal
