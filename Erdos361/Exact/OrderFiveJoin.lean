module

public import Erdos361.Exact.RampFiveMoreReal
import Erdos361.Exact.OrderFiveDense
public import Erdos361.Exact.HalfMiddleCount
import Erdos361.Exact.RampFiveMoreUpper
import Erdos361.Exact.RampFiveUpper
import Erdos361.Exact.RampFiveUpperHigh
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Comparing the interval and order-five counts at 17/36

The lower cutoff uses the ordinary floor. The reflected prefix can
end one place earlier. The two comparisons below include both
roundings and do not assume a classification of extremal sets.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- For either rounding the interval strictly wins below half.
Above half it can tie the ramp. -/
theorem order_five_compare {n N : ℕ} (h6 : 6 ∣ n) (hn : 1000 ≤ n)
    (hl : 17 * n ≤ 36 * (N + 1)) (hu : 36 * N ≤ 17 * n) :
    rampFiveMoreCount N n + 1 < N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      n / 2 - N + rampFiveMoreCount N n ≤ n / 6 + 1 := by
  have hL : 4 ≤ triangularInverse (n - 2 * N) := by
    have ht := (triangularInverse_spec (n - 2 * N)).2
    by_contra! h
    have hm := Nat.mul_le_mul (show triangularInverse (n - 2 * N) + 1 ≤ 4 by omega)
      (show triangularInverse (n - 2 * N) + 2 ≤ 5 by omega)
    omega
  unfold rampFiveMoreCount rampFiveCount
  split <;> constructor <;> omega

/-- At the reflected floor, the interval wins by one except for
eight residue classes where the constructions tie. -/
theorem order_five_ties {n : ℕ} (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n) :
    let N := n - 19 * n / 36 - 1
    n / 6 + 1 = n / 2 - N + rampFiveMoreCount N n +
      if n % 180 ∈ ({12, 24, 36, 48, 72, 96, 108, 144} : Finset ℕ) then 0 else 1 := by
  have hbase : ∀ i : Fin 30, ¬ 5 ∣ 6 * i.val →
      let r := 6 * i.val
      let N := r - 19 * r / 36 - 1
      r / 6 + 1 = r / 2 - N + rampFiveMoreCount N r +
        if r ∈ ({12, 24, 36, 48, 72, 96, 108, 144} : Finset ℕ) then 0 else 1 := by
    decide
  let r := n % 180
  have hr : 6 * (r / 6) = r := by unfold r; omega
  have hb := hbase ⟨r / 6, by unfold r; omega⟩
  change ¬ 5 ∣ 6 * (r / 6) → _ at hb
  simp only [hr] at hb
  specialize hb (by unfold r; omega)
  have h4 : 4 ∣ n ↔ 4 ∣ r := by unfold r; omega
  let N := n - 19 * n / 36 - 1
  let R := r - 19 * r / 36 - 1
  have hN : N = 85 * (n / 180) + R := by unfold N R r; omega
  have ht : rampFiveMoreCount N n = 25 * (n / 180) + rampFiveMoreCount R r := by
    unfold rampFiveMoreCount rampFiveCount
    simp only [h4]
    unfold R r at *
    omega
  dsimp only
  rw [ht]
  unfold N R r at *
  omega

/-- Both interval counts are attained, independently of the stability argument. -/
theorem order_five_endpoint_lower {n N : ℕ} (h6 : 6 ∣ n) (hn : 1000 ≤ n)
    (hl : 17 * n ≤ 36 * (N + 1)) (hu : 36 * N ≤ 17 * n) :
    N - n / 3 + 1 + triangularInverse (n - 2 * N) ≤ intervalMaximumSize N n ∧
      n / 6 + 1 ≤ intervalMaximumSize (n - N - 1) n :=
  ⟨half_middle_lower h6 (by omega) (by omega), half_middle_lower_high h6 (by omega) (by omega)⟩

/-- A competitive prefix misses few elements of the upper
interval or few multiples of five. -/
def OrderFiveControl (N n : ℕ) : Prop :=
  ∀ C ⊆ Icc 1 N, Avoids C n → N - n / 3 + 1 ≤ C.card →
    HalfMiddleDense N n C ∨
      (¬ 5 ∣ n ∧ 5000 * ((multiplesInInterval N 5 \ C).card + 10) ≤ N)

/-- The finite counts at both roundings follow from the same
classification of prefixes. -/
theorem order_five_join_fixed {n N : ℕ} (h6 : 6 ∣ n) (hn : 1000 ≤ n)
    (hl : 17 * n ≤ 36 * (N + 1)) (hu : 36 * N ≤ 17 * n) (hc : OrderFiveControl N n) :
    intervalMaximumSize N n = N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      intervalMaximumSize (n - N - 1) n = n / 6 + 1 := by
  obtain ⟨hlo, hhi⟩ := order_five_endpoint_lower h6 hn hl hu
  obtain ⟨hleft, hright⟩ := order_five_compare h6 hn hl hu
  have hhalf : 2 * N < n := by omega
  have hroom : n / 4 + 20 ≤ N := by omega
  have hsep : 55 * N ≤ 26 * n := by omega
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hlo
    intro A hA ha
    by_contra! hbad
    rcases hc A hA ha (by omega) with hd | ⟨h5, hd⟩
    · exact hbad.not_ge (half_middle_upper h6 hhalf hA ha hd)
    have hs := order_five_dense h5 (by omega) hsep hA ha (by omega) hd
    unfold rampFiveMoreCount rampFiveCount at hleft
    by_cases h4 : 4 ∣ n
    · have h := ramp_five_upper (by omega : 12 ∣ n) hroom hA ha fun x hx =>
        (hs x hx).imp_right fun v => ⟨v.1, by omega⟩
      rw [ite_eq_left h4] at hleft
      omega
    · have h := ramp_five_more_upper h6 h4 hroom hA ha fun x hx =>
        (hs x hx).imp_right fun v => ⟨v.1, v.2.1⟩
      rw [ite_eq_right h4] at hleft
      omega
  · refine le_antisymm (intervalMaximumSize_le ?_) hhi
    intro A hA ha
    by_contra! hbad
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    rcases hc _ inter_subset_right hav (by omega) with hd | ⟨h5, hd⟩
    · exact hbad.not_ge (half_middle_upper_high h6 hhalf hA ha (hd.mono inter_subset_left))
    have hs := order_five_dense h5 (by omega) hsep inter_subset_right hav (by omega) hd
    have h := ramp_five_upper_high_of_separated h6 hhalf hA ha fun x hx =>
      (hs x hx).imp_right fun v => ⟨v.1, by omega, v.2.2⟩
    unfold rampFiveMoreCount rampFiveCount at hright
    split at hright <;> omega

/-- The two real cutoffs use different integer prefixes. -/
theorem order_five_join_real {n : ℕ} (h6 : 6 ∣ n) (hn : 1000 ≤ n)
    (hc : OrderFiveControl (17 * n / 36) n)
    (hc' : OrderFiveControl (n - 19 * n / 36 - 1) n) :
    maximumSizeReal (17 / 36) n =
      17 * n / 36 - n / 3 + 1 + triangularInverse (n - 2 * (17 * n / 36)) ∧
    maximumSizeReal (19 / 36) n = n / 6 + 1 := by
  have hl : ⌊(17 : ℝ) / 36 * n⌋₊ = 17 * n / 36 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (17 * n) 36
  have hu : ⌊(19 : ℝ) / 36 * n⌋₊ = 19 * n / 36 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (19 * n) 36
  have hlow := (order_five_join_fixed h6 hn (by omega) (by omega) hc).1
  have hhigh := (order_five_join_fixed h6 hn (by omega) (by omega) hc').2
  rw [show n - (n - 19 * n / 36 - 1) - 1 = 19 * n / 36 by omega] at hhigh
  change intervalMaximumSize ⌊(17 : ℝ) / 36 * n⌋₊ n = _ ∧
    intervalMaximumSize ⌊(19 : ℝ) / 36 * n⌋₊ n = _
  rw [hl, hu]
  exact ⟨hlow, hhigh⟩

end Erdos361.Reciprocal
