module

public import Erdos361.Exact.EighthRampExactOfProfile
import Erdos361.Exact.EighthRamp

/-! # Exact order-eleven counts between the two endpoint ties -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem eighth_ramp_interior {s : ℝ} (hl : 91 / 240 < s) (hu : s < 27 / 70)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : EighthRampData U S P a s) : False :=
  (eighth_ramp_alternative D).1.elim hl.ne' hu.ne

/-- The moving cutoff uses three positive labels and its reflection uses six. -/
theorem eighth_ramp_moving {s : ℝ} {M : ℕ → ℕ} (hl : 91 / 240 < s) (hu : s < 27 / 70)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = finalRampCount 11 3 (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = finalRampCount 11 6 (n - M n - 1) n + 4 :=
  eighth_ramp_moving_of_profile (eighth_ramp_interior hl hu) hl hu hM

theorem eighth_ramp_real {s : ℝ} (hl : 91 / 240 < s) (hu : s < 27 / 70) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 3 ⌊s * n⌋₊ n + 3 ∧
      maximumSizeReal (1 - s) n = finalRampCount 11 6 ⌊(1 - s) * n⌋₊ n + 4 :=
  eighth_ramp_real_of_profile (eighth_ramp_interior hl hu) hl hu

theorem square_root_eighth_ramp {s : ℝ} (hl : 91 / 240 < s) (hu : s < 27 / 70) :
    SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) :=
  square_root_eighth_ramp_of_profile (eighth_ramp_interior hl hu) hl hu

end Erdos361.Reciprocal
