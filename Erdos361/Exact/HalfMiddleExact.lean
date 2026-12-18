module

public import Erdos361.Exact.HalfMiddleStable
import Erdos361.Exact.OuterPairs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Unconditional interval counts around one half on multiples of thirty

Use the shorter prefix through M or n - M - 1. The same stability
bound applies on both sides of one half, including the midpoint.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The correction uses the actual endpoint and vanishes at and above
the midpoint. The threshold may depend on the endpoint sequence. -/
theorem half_middle_thirty {c : ℝ} {M : ℕ → ℕ} (hl : 11 / 24 < c) (hu : c < 13 / 24)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 30 ∣ n → intervalMaximumSize (M n) n =
      min (M n) (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * M n) := by
  let N (n : ℕ) := min (M n) (n - M n - 1)
  have hroom : ∀ᶠ n in atTop, M n < n := by
    filter_upwards [hM.eventually (gt_mem_nhds (show c < 1 by linarith)), eventually_gt_atTop 0]
      with n hm hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (div_lt_one hn').mp hm
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (min c (1 - c))) := by
    have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := hM.min ((tendsto_const_nhds (x := (1 : ℝ))).sub hM |>.sub hone)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hroom, eventually_gt_atTop 0] with n hm hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [N, Nat.cast_min, Nat.cast_sub hm.le, Nat.cast_sub (show 1 ≤ n - M n by omega),
      Nat.cast_one, ← min_div_div_right hn'.le, sub_div, div_self hn'.ne']
  have hlo : 11 / 24 < min c (1 - c) := lt_min hl (by linarith)
  have hhi : min c (1 - c) ≤ 1 / 2 := by
    rcases min_choice c (1 - c) with h | h
    · linarith [min_le_right c (1 - c)]
    · linarith [min_le_left c (1 - c)]
  filter_upwards [half_middle_stable hlo hhi hN, hN.eventually (lt_mem_nhds hlo), hroom,
    eventually_gt_atTop 0] with n hstab hcut hm hn
  intro h30
  have h6 : 6 ∣ n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hleft : 4 * n < 9 * N n := by
    exact_mod_cast (show 4 * (n : ℝ) < 9 * N n by linarith [(lt_div_iff₀ hn').mp hcut])
  have hright : 2 * N n < n := by unfold N; omega
  rcases le_or_gt (M n) (n - M n - 1) with h | h
  · have he : N n = M n := min_eq_left h
    rw [he] at hleft hright hstab
    rw [min_eq_left (show M n ≤ n / 2 by omega)]
    refine le_antisymm (intervalMaximumSize_le ?_) (half_middle_lower h6 hleft hright)
    intro A hA ha
    by_cases hs : M n - n / 3 + 1 ≤ A.card
    · exact half_middle_upper h6 hright hA ha (hstab h30 A hA ha hs)
    · omega
  · have he : n - N n - 1 = M n := by unfold N; omega
    rw [show n - 2 * M n = 0 by omega, show triangularInverse 0 = 0 by simp [triangularInverse],
      show min (M n) (n / 2) - n / 3 + 1 + 0 = n / 6 + 1 by omega, ← he]
    refine le_antisymm (intervalMaximumSize_le ?_) (half_middle_lower_high h6 hleft hright)
    intro A hA ha
    by_contra! hs
    have hp := outer_pairs (N := N n) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 (N n)) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    have hd := hstab h30 _ inter_subset_right hav (by omega)
    exact hs.not_ge (half_middle_upper_high h6 hright hA ha (hd.mono inter_subset_left))

theorem maximumSizeReal_half_middle_thirty {c : ℝ} (hl : 11 / 24 < c) (hu : c < 13 / 24) :
    ∀ᶠ n in atTop, 30 ∣ n → maximumSizeReal c n =
      min ⌊c * n⌋₊ (n / 2) - n / 3 + 1 + triangularInverse (n - 2 * ⌊c * n⌋₊) :=
  half_middle_thirty (M := fun n => ⌊c * n⌋₊) hl hu
    (Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith))))

end Erdos361.Reciprocal
