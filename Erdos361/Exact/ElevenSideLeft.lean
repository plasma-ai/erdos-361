module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.Exact.ElevenSideLeftBounds
import Erdos361.Exact.ElevenSideLeftJoint
import Erdos361.Exact.ElevenSideLeftShort
import Erdos361.Exact.ElevenSideLeftSmall

/-! # Excluding positive minimum scales below three tenths on multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

/-- A profile attaining the order-eleven ramp strictly between its
left endpoint and three tenths cannot have positive minimum scale. -/
theorem eleven_side_left {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10) (hm : P s = (3 * s - 3 / 10) / 11)
    (ha : 0 < a) : False := by
  obtain ⟨hex, hsparse, hc⟩ := eleven_side_left_bounds hP hS hl hu hm ha
  rcases le_total a shortStart with hs | hs
  · exact eleven_side_left_small hP hS hl hu hm hex hsparse ha hs
  rcases le_total a middleStart with hm' | hm'
  · exact eleven_side_left_short hP hS hl hu hm hex hs hm'
  exact eleven_side_left_joint hP hS hl hu hm hex hsparse hm' hc

end Erdos361.Reciprocal
