module

public import Erdos361.Exact.OuterLowResidualNineRows
import Erdos361.Exact.OuterLowResidualEightCover
import Erdos361.Exact.OuterLowResidualEightReflection
import Erdos361.Exact.OuterLowResidualNineSingle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual alternative of band eight cannot be competitive -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsResidual

theorem outer_low_residual_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : OuterProfileData U S P a s 8)
    (hdiv : ∀ᶠ n : ℕ in U, 2520 ∣ n) (ha : a ≤ 7 / 90) (R : OuterLowResidual U S 8) :
    False := by
  refine outer_low_residual_rows (A := 79 / 1000) (C := 7 / 50) D hdiv (by linarith) R
    (by decide) (by decide) (by norm_num) residual8_caps_nonneg residual8_ranks residual8_top ?_
  intro n x T G hn hx hxS hmin hmiss hT hd hsparse α mass hα hm
  norm_num only [Nat.cast_ofNat] at hm
  rcases le_total α (7 / 90) with h | h
  · refine outer_low_eight_cover (by unfold α; positivity) h (fun _ => le_max_left _ _) hm ?_ ?_
    · exact scalarMixedRows_of_physical hn hx hxS hmiss hd le_rfl le_rfl hsparse
    · exact outer_low_eight_reflection hn hx hxS hmin hmiss hT hd
  · exact outer_low_eight_single h hα hm

end Erdos361.Reciprocal
