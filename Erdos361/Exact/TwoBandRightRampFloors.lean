module

public import Erdos361.Exact.FinalSwitchFloors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The order-eleven comparison at 83/280 -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Increasing the multiplier of 420 by 22 adds an integer
to every floor in both ramp counts. -/
private theorem two_band_right_ramp_period (r k : ℕ) :
    let n := 420 * (r + 22 * k)
    let t := 420 * r
    finalRampCount 11 2 (83 * n / 280) n =
      finalRampCount 11 2 (83 * t / 280) t + 495 * k ∧
    finalRampCount 11 7 (197 * n / 280) n =
      finalRampCount 11 7 (197 * t / 280) t + 2376 * k := by
  constructor
  · have hterm (i : ℕ) (hi : i ∈ range 3) :
        (83 * (420 * (r + 22 * k)) / 280 - i * (420 * (r + 22 * k) / 10)) / 11 =
          (83 * (420 * r) / 280 - i * (420 * r / 10)) / 11 + (249 - 84 * i) * k := by
      rw [mem_range] at hi
      interval_cases i <;> omega
    change (∑ i ∈ range 3, _) = (∑ i ∈ range 3, _) + _
    rw [sum_congr rfl hterm, sum_add_distrib]
    norm_num [sum_range_succ]
    omega
  · have hterm (i : ℕ) (hi : i ∈ range 8) :
        (197 * (420 * (r + 22 * k)) / 280 - i * (420 * (r + 22 * k) / 10)) / 11 =
          (197 * (420 * r) / 280 - i * (420 * r / 10)) / 11 + (591 - 84 * i) * k := by
      rw [mem_range] at hi
      interval_cases i <;> omega
    change (∑ i ∈ range 8, _) = (∑ i ∈ range 8, _) + _
    rw [sum_congr rfl hterm, sum_add_distrib]
    norm_num [sum_range_succ]
    omega

set_option maxHeartbeats 2000000 in
private theorem two_band_right_ramp_residues (r : ℕ) (hr : r < 22) :
    let n := 420 * r
    let D := (3 * n + 55) / 56
    ¬ 11 ∣ n →
    finalRampCount 11 2 (83 * n / 280) n + 1 + r % 2 = D ∧
    finalRampCount 11 7 (197 * n / 280) n + 4 + n / 2 = 197 * n / 280 + D := by
  interval_cases r <;> decide

/-- At 83/280 the two bands beat the ramp at both cutoffs. -/
theorem two_band_right_ramp_floor {n : ℕ} (hd : 420 ∣ n) (hp : ¬ 11 ∣ n) :
    let L := 83 * n / 280
    let M := 197 * n / 280
    let D := (3 * n + 55) / 56
    finalRampCount 11 2 L n + 4 ≤ D + 4 ∧
    finalRampCount 11 7 M n + 4 ≤ n / 2 - (n - M - 1) + D + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have h := two_band_right_ramp_period (w % 22) (w / 22)
  dsimp only at h ⊢
  rw [Nat.mod_add_div] at h
  have hr := two_band_right_ramp_residues (w % 22) (Nat.mod_lt _ (by decide))
  dsimp only at hr
  obtain ⟨hr₁, hr₂⟩ := hr (by omega)
  rw [h.1, h.2]
  constructor <;> omega

end Erdos361.Reciprocal
