module

public import Erdos361.Exact.RampFiveReal
public import Erdos361.Exact.TenHighExact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Integer evaluation of the two formulas at three and seven tenths

The two outputs use different integer endpoints. The proof below
covers the outer cases and the pure three-band case. The full theorem
combining these with orders seven and eleven is in TenthsAll.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Evaluate the eventual counts at three and seven tenths. -/
def tenthsValues (n : ℕ) : ℕ × ℕ :=
  let M := 3 * n / 10
  let N := n - 7 * n / 10 - 1
  if 420 ∣ n then ((3 * n + 280) / 55, (14 * n + 85) / 55)
  else if 60 ∣ n then
    let R := fun x => x / 7 + ((x + n) / 7 - n / 6)
    (R M + 3, n / 2 - N + R N + 1)
  else if 12 ∣ n then
    (rampFiveCount M n + 2, n / 2 - N + rampFiveCount N n + 1)
  else
    let q := if 2 ∣ n then (if 3 ∣ n then 4 else 3) else 2
    (M / q + q - 2, n / 2 - N + N / q)

/-- At n = 10v with 11 ∤ n, compare the order-eleven candidate with
the three-band candidate. Only the higher cutoff can give equality. -/
theorem tenths_compare {v : ℕ} (h : ¬ 11 ∣ 10 * v) :
    let lower := v / 11 + 2 * v / 11 + 3 * v / 11 + 4
    let upper := lower + 4 * v / 11 + 5 * v / 11 + 6 * v / 11 + 7 * v / 11
    lower < (3 * (10 * v) + 280) / 55 ∧ upper ≤ (14 * (10 * v) + 85) / 55 ∧
      (upper = (14 * (10 * v) + 85) / 55 ↔ (10 * v) % 11 ∈ ({3, 5, 7, 9, 10} : Finset ℕ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hr : v % 11 < 11 := Nat.mod_lt _ (by decide)
  interval_cases hres : v % 11 <;> omega

private theorem tenths_nondivisor {n : ℕ} (hn : 0 < n) (h : ¬ 12 ∣ n) :
    leastNondivisor n = if 2 ∣ n then (if 3 ∣ n then 4 else 3) else 2 := by
  have hlo := two_le_leastNondivisor n
  have hnd := leastNondivisor_not_dvd hn
  have h₂ : 2 < leastNondivisor n → 2 ∣ n := dvd_of_lt_leastNondivisor (by decide)
  have h₃ : 3 < leastNondivisor n → 3 ∣ n := dvd_of_lt_leastNondivisor (by decide)
  have h₄ : 4 < leastNondivisor n → 4 ∣ n := dvd_of_lt_leastNondivisor (by decide)
  split_ifs with h2 h3
  · have hne₂ : leastNondivisor n ≠ 2 := fun he => hnd (he.symm ▸ h2)
    have hne₃ : leastNondivisor n ≠ 3 := fun he => hnd (he.symm ▸ h3)
    omega
  · have hne₂ : leastNondivisor n ≠ 2 := fun he => hnd (he.symm ▸ h2)
    omega
  · omega

/-- The table on all sufficiently large targets outside the multiples
of sixty and on the multiples of 4620. -/
theorem tenths_exact :
    ∀ᶠ n in atTop, (¬ 60 ∣ n) ∨ 4620 ∣ n →
      (maximumSizeReal (3 / 10) n, maximumSizeReal (7 / 10) n) = tenthsValues n := by
  have ho := third_outer_exact (c := 3 / 10) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num] at ho
  filter_upwards [ho, maximumSizeReal_tenths, eventually_gt_atTop 0] with n hout ht hn
  rintro (h | h)
  · have h420 : ¬ 420 ∣ n := fun hd => h ((by decide : 60 ∣ 420).trans hd)
    have h₃ : ⌊(3 / 10 : ℝ) * n⌋₊ = 3 * n / 10 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 10
    have h₇ : ⌊(7 / 10 : ℝ) * n⌋₊ = 7 * n / 10 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (7 * n) 10
    rw [(hout h).1, (hout h).2]
    by_cases h12 : 12 ∣ n
    · norm_num [tenthsValues, thirdOuterValue, h12, h, h420, h₃, h₇]
    · norm_num [tenthsValues, thirdOuterValue, outerValue, h12, h, h420, h₃, h₇,
        tenths_nondivisor hn h12]
  · have hd : 420 ∣ n := (by decide : 420 ∣ 4620).trans h
    rw [(ht h).1, (ht h).2]
    simp only [tenthsValues, ite_eq_left hd, Prod.mk.injEq]
    constructor <;> omega

end Erdos361.Reciprocal
