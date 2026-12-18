module

public import Erdos361.Exact.OuterLowResidualNineRows
import Erdos361.Exact.OuterLowResidualNineCover
import Erdos361.Exact.OuterLowResidualNineSingle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual alternative of band nine cannot be competitive -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsResidual

theorem outer_low_residual_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : OuterProfileData U S P a s 9)
    (hdiv : ∀ᶠ n : ℕ in U, 27720 ∣ n) (ha : a ≤ 7 / 110) (R : OuterLowResidual U S 9) :
    False := by
  refine outer_low_residual_rows (A := 65 / 1000) (C := 6 / 47) D hdiv (by linarith) R
    (by decide) (by decide) (by norm_num) residual_caps_nonneg residual_ranks residual_top ?_
  intro n x T G hn hx _ _ _ _ _ _ α mass hα hm
  norm_num only [Nat.cast_ofNat] at hm
  rcases le_total α (7 / 110) with h | h
  · exact outer_low_nine_cover (by unfold α; positivity) h hm
  · exact outer_low_nine_single h hα hm

end Erdos361.Reciprocal
