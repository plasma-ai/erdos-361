module

public import Erdos361.Exact.SevenFinite
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.SevenRangeProfile
import Mathlib.Tactic.Linarith

/-! # Both order-seven counts from eight twenty-sevenths to the transition -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Every sequence converging to a point of the interval eventually
fits the finite bounds in both directions. -/
theorem seven_range_exact {s : ℝ} {M : ℕ → ℕ} (hl : 8 / 27 ≤ s) (hu : s < 19 / 60)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      intervalMaximumSize (M n) n = sevenCount (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + sevenCount (M n) n + 1 := by
  filter_upwards [seven_range_stability hl hu hlim, eventually_ge_atTop 100000,
    hlim.eventually (lt_mem_nhds (show 20 / 100 < s by linarith)),
    hlim.eventually (gt_mem_nhds (show s < 32 / 100 by linarith))] with n hh hn hlo hhi
  intro h60 h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  apply third_join_seven_finite h60 h7 _ _ hn (hh h60 h7)
  · exact_mod_cast (show 20 * (n : ℝ) ≤ 100 * M n by linarith)
  · exact_mod_cast (show 100 * (M n : ℝ) ≤ 32 * n by linarith)

/-- The direct and reflected floors can differ by one at integral cutoffs. -/
theorem seven_range_real {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 19 / 60) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal s n = sevenCount ⌊s * n⌋₊ n + 3 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + sevenCount N n + 1 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [seven_range_exact hl hu hM, seven_range_exact hl hu hN,
    eventually_gt_atTop 0] with n hlow hhigh hn
  intro hd h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
    (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn')
  have hh := (hhigh hd h7).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at hh
  exact ⟨(hlow hd h7).1, hh⟩

end Erdos361.Reciprocal
