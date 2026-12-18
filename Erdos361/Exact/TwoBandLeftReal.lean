module

public import Erdos361.Exact.TwoBandLeftExact
import Erdos361.Exact.TwoBandLeftFloors
import Mathlib.Tactic.Linarith

/-! # Both fixed cutoffs from 79/280 through two sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The short count changes at two sevenths. The reflected count
changes at 79/280 precisely for targets divisible by eight. -/
theorem two_band_left_real {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7)
    (hc : TwoBandLeftControl s) :
    ∀ᶠ n in atTop, 420 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - 13 * n / 56 + (if s = 2 / 7 then 4 else 8) ∧
      maximumSizeReal (1 - s) n = (15 * n + 55) / 56 +
        (if s = 79 / 280 ∧ 8 ∣ n then 2 else 1) := by
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (show 0 ≤ 1 - s by linarith) (by linarith) n
  filter_upwards [two_band_left_exact hl hu hc (M := fun n => ⌊s * n⌋₊) hM,
    two_band_left_exact hl hu hc hN, two_band_left_floors hl hu,
    eventually_gt_atTop 0] with n hm hn he hn0
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlt : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' hn0.ne').mpr
    (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have h := (hn hd).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at h
  exact ⟨(hm hd).1.trans (he hd).1, h.trans (he hd).2⟩

end Erdos361.Reciprocal
