module

public import Erdos361.Exact.TwoBandRightFinite
import Erdos361.Exact.TwoBandTransfer
import Mathlib.Tactic.Linarith

/-! # Moving cutoffs at and below the two-band endpoints -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem two_band_right_of_profile {s B : ℝ} (hl : 2 / 7 < s) (hu : s ≤ B)
    (hc : TwoBandProfile s B) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, TwoBandRightClass B n →
      intervalMaximumSize (M n) n = twoBandRightLow s (M n) n ∧
      intervalMaximumSize (n - M n - 1) n = twoBandRightHigh s (n - M n - 1) n := by
  filter_upwards [two_band_stable hl hu hc hM, eventually_ge_atTop (10 ^ 18),
    hM.eventually (lt_mem_nhds hl),
    hM.eventually (lt_mem_nhds (show s - 1 / 10000 < s by linarith)),
    hM.eventually (gt_mem_nhds (show s < s + 1 / 10000 by linarith))] with n h hn hlo h₁ h₂
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hlo h₁
  rw [div_lt_iff₀ hn'] at h₂
  apply two_band_right_finite hd.1 hn _ _ _ _ (h hd.1 hd.2)
  · exact_mod_cast (show 2 * (n : ℝ) ≤ 7 * M n by linarith)
  · have := mul_le_mul_of_nonneg_right (hu.trans hd.le) hn'.le
    exact_mod_cast (show 10000 * (M n : ℝ) ≤ 2995 * n by linarith)
  · intro hs
    rw [hs] at h₁ h₂
    constructor
    · exact_mod_cast (show 295 * (n : ℝ) ≤ 1000 * M n by linarith)
    · exact_mod_cast (show 1000 * (M n : ℝ) ≤ 299 * n by linarith)
  · intro hs
    rw [hs] at h₁
    exact_mod_cast (show 298 * (n : ℝ) ≤ 1000 * M n by linarith)

end Erdos361.Reciprocal
