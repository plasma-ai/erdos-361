module

public import Erdos361.Exact.FinalSwitchFloors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The order-thirteen comparison at 133/440 -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Increasing the multiplier of 4620 by 26 adds an integer
to every floor in both ramp counts. -/
private theorem ten_side_ramp_period (r k : ℕ) :
    let n := 4620 * (r + 26 * k)
    let t := 4620 * r
    finalRampCount 13 3 (133 * n / 440) n =
      finalRampCount 13 3 (133 * t / 440) t + 6552 * k ∧
    finalRampCount 13 8 (307 * n / 440) n =
      finalRampCount 13 8 (307 * t / 440) t + 30303 * k := by
  constructor
  · have hterm (i : ℕ) (hi : i ∈ range 4) :
        (133 * (4620 * (r + 26 * k)) / 440 - i * (4620 * (r + 26 * k) / 12)) / 13 =
          (133 * (4620 * r) / 440 - i * (4620 * r / 12)) / 13 + (2793 - 770 * i) * k := by
      rw [mem_range] at hi
      interval_cases i <;> omega
    change (∑ i ∈ range 4, _) = (∑ i ∈ range 4, _) + _
    rw [sum_congr rfl hterm, sum_add_distrib]
    norm_num [sum_range_succ]
    omega
  · have hterm (i : ℕ) (hi : i ∈ range 9) :
        (307 * (4620 * (r + 26 * k)) / 440 - i * (4620 * (r + 26 * k) / 12)) / 13 =
          (307 * (4620 * r) / 440 - i * (4620 * r / 12)) / 13 + (6447 - 770 * i) * k := by
      rw [mem_range] at hi
      interval_cases i <;> omega
    change (∑ i ∈ range 9, _) = (∑ i ∈ range 9, _) + _
    rw [sum_congr rfl hterm, sum_add_distrib]
    norm_num [sum_range_succ]
    omega

set_option maxHeartbeats 2000000 in
private theorem ten_side_ramp_residues (r : ℕ) (hr : r < 26) :
    let n := 4620 * r
    ¬ 13 ∣ n →
    finalRampCount 13 3 (133 * n / 440) n + 2 = 3 * n / 55 ∧
    finalRampCount 13 8 (307 * n / 440) n + 4 + n / 2 = 307 * n / 440 + 3 * n / 55 := by
  interval_cases r <;> decide

/-- At the tie the three bands beat the ramp by three terms below
and one term at the reflected cutoff. -/
theorem ten_side_ramp_tie {n : ℕ} (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) :
    let L := 133 * n / 440
    let M := 307 * n / 440
    finalRampCount 13 3 L n + 4 + 3 = 3 * n / 55 + 5 ∧
    finalRampCount 13 8 M n + 5 + 1 = n / 2 - (n - M - 1) + 3 * n / 55 + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have h := ten_side_ramp_period (w % 26) (w / 26)
  dsimp only at h ⊢
  rw [Nat.mod_add_div] at h
  have hr := ten_side_ramp_residues (w % 26) (Nat.mod_lt _ (by decide))
  dsimp only at hr
  obtain ⟨hr₁, hr₂⟩ := hr (by omega)
  rw [h.1, h.2]
  constructor <;> omega

end Erdos361.Reciprocal
