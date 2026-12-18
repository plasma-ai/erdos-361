module

public import Erdos361.Exact.TwoBandLeftFinite
import Erdos361.Exact.TwoBandLeftTransfer
import Mathlib.Tactic.Linarith

/-! # The two-band table for moving cutoffs through two sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem two_band_left_exact {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7)
    (hc : TwoBandLeftControl s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n →
      intervalMaximumSize (M n) n = twoBandLeftLow s (M n) n ∧
      intervalMaximumSize (n - M n - 1) n = twoBandLeftHigh s (M n) n := by
  filter_upwards [two_band_left_stable hl hu hc hM, eventually_ge_atTop (10 ^ 18),
    hM.eventually (lt_mem_nhds (by linarith : 282 / 1000 < s)),
    hM.eventually (gt_mem_nhds (by linarith : s < 300 / 1000))] with n h hn h₁ h₂
  intro hd
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [lt_div_iff₀ hn'] at h₁
  rw [div_lt_iff₀ hn'] at h₂
  refine two_band_left_finite hd hn ?_ ?_ (h hd)
  · exact_mod_cast (show 282 * (n : ℝ) ≤ 1000 * M n by linarith)
  · exact_mod_cast (show 1000 * (M n : ℝ) ≤ 300 * n by linarith)

end Erdos361.Reciprocal
