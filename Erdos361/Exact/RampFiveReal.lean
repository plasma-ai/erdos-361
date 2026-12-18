module

public import Erdos361.Exact.RampFiveOuter
import Erdos361.Exact.RampShape
import Erdos361.Exact.RampShapeMargin

/-!
# Exact values on the two open intervals adjoining one third and two thirds

The ramp modulo five and the least-nondivisor counts together cover
every target outside the multiples of sixty.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At both integer cutoffs the same density estimate controls the
exceptional residue and gives the exact optimum. -/
theorem ramp_five_exact {M : ℕ → ℕ} {c : ℝ} (hl : 1 / 4 < c) (hu : c < 1 / 3)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 12 ∣ n → ¬ 5 ∣ n →
      intervalMaximumSize (M n) n = rampFiveCount (M n) n + 2 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveCount (M n) n + 1 := by
  filter_upwards [ramp_five_margin hl hu hlim, ramp_five_stability hl hu hlim]
    with n hm hs
  intro h12 h5
  exact ramp_five_finite h12 h5 hm.1 hm.2 (hs h12 h5)

/-- One threshold works for the cutoffs c and 1 - c, with rounding
at the two endpoints handled separately. -/
theorem third_outer_exact {c : ℝ} (hl : 1 / 4 < c) (hu : c < 1 / 3) :
    ∀ᶠ n in atTop, ¬ 60 ∣ n →
      maximumSizeReal c n = thirdOuterValue c n ∧
      maximumSizeReal (1 - c) n = thirdOuterValue (1 - c) n :=
  third_outer_exact_of_ramp hl hu fun _ => ramp_five_exact hl hu

end Erdos361.Reciprocal
