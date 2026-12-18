module

public import Erdos361.UpperBound.Rows.Row26.LeftRectangleLow

import Erdos361.Certificates.Row26Left.RectangleRightLowData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The lower Apéry rectangles on the right cutoff band -/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleRightLow

/-- The first right rectangle band follows from the checked cover and the doubled cap. -/
theorem rightRectanglesLow_of_doubled {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hdoubled : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
        133 / 5720 ≤ a → a ≤ 7 / 250 → bound s < P s → WindowPairCapUpTo P a s) :
    ScaledPrefixBound 4620 s (bound s) (133 / 5720) (7 / 250) := by
  exact rectanglesLow_of_gates (by linarith) hs₁
    (start := NQ.ofFrac 7 23) (finish := NQ.ofFrac 11 36)
    (by simpa [NQ.val_ofFrac] using hs₀) (by simpa [NQ.val_ofFrac] using hs₁)
    (by norm_num [NQ.val_ofFrac]) slabs_ok cover_ok hdoubled (tripledGate_right hs₀ hs₁)

end Erdos361.Row26
