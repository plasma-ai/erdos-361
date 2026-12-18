module

public import Erdos361.Exact.FinalSwitchFloors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # The two floor comparisons at eleven thirty-sixths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The inverse triangular term absorbs the entire lower ramp correction. -/
theorem thirteen_join_floor_low {n : ℕ} (hd : 4620 ∣ n) (hn : 100 ≤ n) :
    let N := 11 * n / 36
    finalRampCount 13 3 N n + 4 ≤ N - n / 4 + 2 + triangularInverse (n - 3 * N + 2) := by
  have h : 2 ≤ triangularInverse (n - 3 * (11 * n / 36) + 2) := by
    have hlt := (triangularInverse_spec (n - 3 * (11 * n / 36) + 2)).2
    generalize triangularInverse (n - 3 * (11 * n / 36) + 2) = L at *
    by_contra! hL
    interval_cases L <;> omega
  obtain ⟨w, rfl⟩ := hd
  norm_num [finalRampCount, sum_range_succ, show 4620 * w / 12 = 385 * w by omega]
  omega

/-- Each of the nine floors shifts by an integer when the multiplier
of 4620 increases by 39. Their shifts add up to the interval increment. -/
private theorem thirteen_join_period (r k : ℕ) :
    let n := 4620 * (r + 39 * k)
    finalRampCount 13 8 (25 * n / 36) n =
      finalRampCount 13 8 (25 * (4620 * r) / 36) (4620 * r) + 45045 * k := by
  have hterm (i : ℕ) (hi : i ∈ range 9) :
      (25 * (4620 * (r + 39 * k)) / 36 - i * (4620 * (r + 39 * k) / 12)) / 13 =
        (25 * (4620 * r) / 36 - i * (4620 * r / 12)) / 13 + (9625 - 1155 * i) * k := by
    rw [mem_range] at hi
    interval_cases i <;> omega
  change (∑ i ∈ range 9, _) = (∑ i ∈ range 9, _) + _
  rw [sum_congr rfl hterm, sum_add_distrib]
  norm_num [sum_range_succ]
  omega

set_option maxHeartbeats 2000000 in
private theorem thirteen_join_residues (r : ℕ) (hr : r < 39) :
    let n := 4620 * r
    (if 13 ∣ n then n / 4 + 1 else
      max (finalRampCount 13 8 (25 * n / 36) n + 5) (n / 4 + 1)) =
      n / 4 + 1 + if r = 31 ∨ r = 34 then 1 else 0 := by
  interval_cases r <;> decide

/-- At the reflected cutoff the two exceptional residues gain one site. -/
theorem thirteen_join_floor_high {n : ℕ} (hd : 4620 ∣ n) :
    (if 13 ∣ n then n / 4 + 1 else
      max (finalRampCount 13 8 (25 * n / 36) n + 5) (n / 4 + 1)) =
      n / 4 + 1 + if n / 4620 % 39 = 31 ∨ n / 4620 % 39 = 34 then 1 else 0 := by
  obtain ⟨w, rfl⟩ := hd
  have h := thirteen_join_period (w % 39) (w / 39)
  dsimp only at h
  rw [Nat.mod_add_div] at h
  have hr := thirteen_join_residues (w % 39) (Nat.mod_lt _ (by decide))
  dsimp only at hr
  rw [h]
  have he : 13 ∣ 4620 * w ↔ 13 ∣ 4620 * (w % 39) := by omega
  simp only [he, show 4620 * w / 4620 = w by omega]
  split_ifs at * <;> omega

end Erdos361.Reciprocal
