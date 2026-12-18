module

public import Erdos361.Exact.TenSideRealBounds
import Erdos361.Exact.ElevenSideExactMoving
import Erdos361.Exact.TenSideInterval
import Erdos361.Exact.TenSideRampFloors
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Selecting the two order-ten ties after rounding

The reflected band count uses the short prefix ending at n - M - 1,
where M is the floor of the reflected real cutoff.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem ten_side_fixed {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    (P : ℕ → Prop) (F : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ n in atTop, P n →
        intervalMaximumSize (M n) n = F (M n) n ∧
        intervalMaximumSize (n - M n - 1) n = G (M n) (n - M n - 1) n) :
    ∀ᶠ n in atTop, P n →
      maximumSizeReal s n = F ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = G (n - ⌊(1 - s) * n⌋₊ - 1) ⌊(1 - s) * n⌋₊ n := by
  apply eleven_side_fixed (s := s) (by linarith) (by linarith) P F (fun M n => G (n - M - 1) M n)
  intro M hM
  filter_upwards [h M hM, hM.eventually (gt_mem_nhds (by linarith : s < 1)),
    eventually_gt_atTop 0] with n he hr hn
  intro hp
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : M n < n := by exact_mod_cast (div_lt_one hpos).mp hr
  rw [show n - (n - M n - 1) - 1 = M n by omega]
  exact he hp

private theorem ten_side_div_floor {n : ℕ} (hd : 4620 ∣ n) :
    ⌊((67 : ℝ) / 220) * n⌋₊ = 67 * n / 220 ∧
      n - ⌊(1 - (67 : ℝ) / 220) * n⌋₊ - 1 = 67 * n / 220 - 1 := by
  have h : ⌊(1 - (67 : ℝ) / 220) * n⌋₊ = 153 * n / 220 := by
    rw [show (1 : ℝ) - 67 / 220 = 153 / 220 by norm_num, div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (153 * n) 220
  refine ⟨?_, by omega⟩
  rw [div_mul_eq_mul_div]
  simpa using Nat.floor_div_eq_div (K := ℝ) (67 * n) 220

private theorem ten_side_free_floor (n : ℕ) :
    ⌊((133 : ℝ) / 440) * n⌋₊ = 133 * n / 440 ∧
      ⌊(1 - (133 : ℝ) / 440) * n⌋₊ = 307 * n / 440 := by
  constructor
  · rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (133 * n) 440
  · rw [show (1 : ℝ) - 133 / 440 = 307 / 440 by norm_num, div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (307 * n) 440

theorem ten_side_real_of_moving {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    (hfree : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ n in atTop, 4620 ∣ n ∧ ¬ 13 ∣ n →
        intervalMaximumSize (M n) n = tenSideChoose s (133 / 440)
          (3 * n / 55 + 5) (finalRampCount 13 3 (M n) n + 4) ∧
        intervalMaximumSize (n - M n - 1) n = tenSideChoose s (133 / 440)
          (n / 2 - M n + 3 * n / 55 + 1) (finalRampCount 13 8 (n - M n - 1) n + 5))
    (hdiv : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) →
      ∀ᶠ n in atTop, 60060 ∣ n →
        intervalMaximumSize (M n) n = tenSideChoose s (67 / 220)
          (3 * n / 55 + 5) (M n - n / 4 + 2 + triangularInverse (n - 3 * M n + 2)) ∧
        intervalMaximumSize (n - M n - 1) n = tenSideChoose s (67 / 220)
          (n / 2 - M n + 3 * n / 55 + 1) (n / 4 + 1)) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      maximumSizeReal s n = tenSideRealLow s n ∧
      maximumSizeReal (1 - s) n = tenSideRealHigh s n := by
  have hf := ten_side_fixed hl hu (fun n => 4620 ∣ n ∧ ¬ 13 ∣ n)
    (fun N n => tenSideChoose s (133 / 440) (3 * n / 55 + 5) (finalRampCount 13 3 N n + 4))
    (fun N M n => tenSideChoose s (133 / 440) (n / 2 - N + 3 * n / 55 + 1)
      (finalRampCount 13 8 M n + 5)) hfree
  have hd := ten_side_fixed hl hu (fun n => 60060 ∣ n)
    (fun N n => tenSideChoose s (67 / 220) (3 * n / 55 + 5)
      (N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)))
    (fun N _ n => tenSideChoose s (67 / 220) (n / 2 - N + 3 * n / 55 + 1) (n / 4 + 1)) hdiv
  filter_upwards [hf, hd, eventually_ge_atTop 1000000] with n hfree hdiv hn
  intro h
  by_cases hp : 13 ∣ n
  · have hd : 60060 ∣ n := (show Nat.Coprime 4620 13 by decide).mul_dvd_of_dvd_of_dvd h hp
    obtain ⟨h₁, h₂⟩ := hdiv hd
    rw [h₁, h₂, tenSideRealLow, tenSideRealHigh]
    simp only [ite_eq_left hp]
    rcases lt_trichotomy s (67 / 220) with hs | rfl | hs
    · simp [tenSideChoose, hs]
    · obtain ⟨hf₁, hf₂⟩ := ten_side_div_floor h
      obtain ⟨ht₁, ht₂⟩ := ten_side_interval_tie h hn
      simp [tenSideChoose, hf₁, hf₂]
      omega
    · simp [tenSideChoose, hs, hs.le.not_gt, hs.ne']
  · obtain ⟨h₁, h₂⟩ := hfree ⟨h, hp⟩
    rw [h₁, h₂, tenSideRealLow, tenSideRealHigh]
    simp only [ite_eq_right hp]
    rcases lt_trichotomy s (133 / 440) with hs | rfl | hs
    · simp [tenSideChoose, hs, hs.le]
    · obtain ⟨hf₁, hf₂⟩ := ten_side_free_floor n
      obtain ⟨ht₁, ht₂⟩ := ten_side_ramp_tie h hp
      simp [tenSideChoose, hf₁, hf₂]
      omega
    · simp [tenSideChoose, hs, hs.not_ge, hs.le.not_gt]

end Erdos361.Reciprocal
