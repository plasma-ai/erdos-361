module

public import Erdos361.UpperBound.Outer.LowBands.Band6Donor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The terminal word in the first band-six donor cell -/

@[expose] public section

namespace Erdos361

open Shared

/-- On the earlier donor cell with a diverging top quotient, the finite
alternatives for the terminal word cannot permit excess. The remaining
alternative forces the donor floor used by `band6_donor_le_of_mixed`. -/
theorem band6_earlyDonor_le_of_terminalWord {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (ha₀ : 33 / 448 ≤ a) (ha₁ : a ≤ 69 / 896)
    (htop : P (9 / 56) ≤ a / 6 + P (9 / 56 - a))
    (hword : let X := P (9 / 56) - P (9 / 56 - a)
      let Y := P (9 / 56 - a)
      let w := 9 / 56 - 2 * a
      5 * X / a + 3 * Y / w ≤ 19 / 16 ∨
        10 * X / a + 3 * Y / w ≤ 7 / 4 ∨ 5 * X + 3 * Y ≤ a) :
    P (9 / 56) ≤ 1 / 56 := by
  by_contra! hexcess
  set X := P (9 / 56) - P (9 / 56 - a)
  set Y := P (9 / 56 - a)
  set w := 9 / 56 - 2 * a
  have ha : 0 < a := by linarith
  have hX₀ : 0 ≤ X := sub_nonneg.mpr (profile_monotone hP.toIsProfile (by linarith))
  have hY₀ : 0 ≤ Y := profile_nonneg hP.toIsProfile _
  have hX₁ : X ≤ (69 / 896 : ℝ) / 6 := by dsimp [X]; linarith
  have hXY : 1 / 56 < X + Y := by dsimp [X, Y]; linarith
  have hw₀ : 0 < w := by dsimp [w]; linarith
  have hw₁ : w ≤ 3 / 224 := by dsimp [w]; linarith
  have hX := div_le_div_of_nonneg_left hX₀ ha ha₁
  have hY := div_le_div_of_nonneg_left hY₀ hw₀ hw₁
  change 5 * X / a + 3 * Y / w ≤ 19 / 16 ∨
    10 * X / a + 3 * Y / w ≤ 7 / 4 ∨ 5 * X + 3 * Y ≤ a at hword
  rcases hword with hlarge | hsmall | hdiverging
  · rw [mul_div_assoc, mul_div_assoc] at hlarge
    linarith only [hlarge, hX, hY, hX₁, hXY]
  · rw [mul_div_assoc, mul_div_assoc] at hsmall
    linarith only [hsmall, hX, hY, hX₁, hXY]
  · have hbound := band6_donor_le_of_mixed hP ha₀ (by linarith)
      (by dsimp [X, Y] at hdiverging; linarith)
    exact hbound.not_gt hexcess

end Erdos361
