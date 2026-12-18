module

public import Erdos361.Exact.SevenFinite
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.BandCountUniform
import Erdos361.Exact.SevenProfile
import Mathlib.Tactic.Linarith

/-!
# Transferring the order-seven counts to a fixed window

Subtract a fifth of the target to center the window at one tenth.
On multiples of sixty this translation has no rounding error.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A sequence with ratio tending to three tenths eventually lies
in the range of the finite counting theorem. -/
theorem seven_exact {M : ℕ → ℕ}
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (3 / 10))) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      intervalMaximumSize (M n) n = sevenCount (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + sevenCount (M n) n + 1 := by
  filter_upwards [ramp_seven_stability hlim, eventually_ge_atTop 100000,
    hlim.eventually (lt_mem_nhds (by norm_num : (20 : ℝ) / 100 < 3 / 10)),
    hlim.eventually (gt_mem_nhds (by norm_num : (3 : ℝ) / 10 < 31 / 100))] with n hh hn hl hu
  intro h60 h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  apply seven_finite h60 h7 _ _ hn (hh h60 h7)
  · exact_mod_cast (show 20 * (n : ℝ) ≤ 100 * M n by linarith)
  · exact_mod_cast (show 100 * (M n : ℝ) ≤ 31 * n by linarith)

/-- One width and one threshold work for every integer endpoint
in the window, including the endpoint used for reflection. -/
theorem seven_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (3 / 10 - δ) * n ≤ (N : ℝ) →
      (N : ℝ) ≤ (3 / 10 + δ) * n → 60 ∣ n → ¬ 7 ∣ n →
        intervalMaximumSize N n = sevenCount N n + 3 ∧
        intervalMaximumSize (n - N - 1) n = n / 2 - N + sevenCount N n + 1 := by
  let P (n N : ℕ) := 60 ∣ n → ¬ 7 ∣ n →
    intervalMaximumSize N n = sevenCount N n + 3 ∧
    intervalMaximumSize (n - N - 1) n = n / 2 - N + sevenCount N n + 1
  have h5 : Tendsto (fun n : ℕ => ((n / 5 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 5)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 5) n
    have he : ⌊1 / (5 : ℝ) * n⌋₊ = n / 5 := by
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 5
    rwa [he] at h
  obtain ⟨δ, hδ, hwin⟩ := band_uniform_both (k := 10)
      (P := fun n m => P n (m + n / 5)) (by decide) (by
    intro M hM
    apply seven_exact (M := fun n => M n + n / 5)
    have h := hM.add h5
    norm_num at h
    simpa only [Nat.cast_add, add_div] using h)
  refine ⟨min δ (1 / 20), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [hwin] with n h
  intro N hl hu h60 h7
  have he : 5 * ((n / 5 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 5 * (n / 5) = n by omega)
  have hsmall := mul_le_mul_of_nonneg_right
    (min_le_right δ (1 / 20)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hlarge := mul_le_mul_of_nonneg_right
    (min_le_left δ (1 / 20)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hN : n / 5 ≤ N := by
    exact_mod_cast (show ((n / 5 : ℕ) : ℝ) ≤ N by linarith)
  have hp := h (N - n / 5)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
  rw [Nat.sub_add_cancel hN] at hp
  exact hp h60 h7

end Erdos361.Reciprocal
