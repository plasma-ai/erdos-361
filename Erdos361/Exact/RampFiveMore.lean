module

public import Erdos361.Exact.RampFiveMoreFinite
public import Erdos361.Exact.RampMore
import Mathlib.Tactic.Linarith

/-!
# Exact counts from one third through three eighths and their reflections

The stability estimate gives the two finite counts for multiples of
six coprime to five. The remaining residue classes outside the multiples
of thirty follow from the formulas for targets not divisible by six.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The order-five counts up to the transition, conditional only on
the positive minimum case above three eighths. -/
theorem ramp_five_more_of_positive {M : ℕ → ℕ} {c : ℝ} (hl : 1 / 3 < c)
    (hu : c < 17 / 36) (hpos : 3 / 8 < c → OrderFivePositive c)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 6 ∣ n → ¬ 5 ∣ n →
      intervalMaximumSize (M n) n = rampFiveMoreCount (M n) n + 1 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveMoreCount (M n) n := by
  filter_upwards [ramp_more_margin hl hu hlim, ramp_more_holes hl hu hpos hlim]
    with n hm hs
  intro h6 h5
  exact ramp_five_more_finite h6 h5 hm.1 hm.2.1 hm.2.2 (hs h6)

/-- Both integer counts hold for every sequence approaching the
given ratio, including sequences approaching three eighths from above. -/
theorem ramp_five_more_exact {M : ℕ → ℕ} {c : ℝ} (hl : 1 / 3 < c) (hu : c ≤ 3 / 8)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 6 ∣ n → ¬ 5 ∣ n →
      intervalMaximumSize (M n) n = rampFiveMoreCount (M n) n + 1 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveMoreCount (M n) n :=
  ramp_five_more_of_positive hl (by linarith) (fun h => (hu.not_gt h).elim) hlim

/-- At both real cutoffs a single threshold works for every target
outside the multiples of thirty. -/
theorem ramp_five_more_real {c : ℝ} (hl : 1 / 3 < c) (hu : c ≤ 3 / 8) :
    ∀ᶠ n in atTop, ¬ 30 ∣ n →
      maximumSizeReal c n = rampFiveMoreValue c n ∧
      maximumSizeReal (1 - c) n = rampFiveMoreValue (1 - c) n :=
  ramp_five_more_real_of_exact (by linarith) (by linarith) fun _ =>
    ramp_five_more_exact hl hu

end Erdos361.Reciprocal
