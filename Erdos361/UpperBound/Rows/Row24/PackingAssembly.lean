module

public import Erdos361.UpperBound.Rows.Row24.LowZ4
public import Erdos361.UpperBound.Rows.Row24.Sliver
public import Erdos361.UpperBound.Rows.Row24.X7Cover

/-! # Row 24: assembly from the upper packing band -/

@[expose] public section

open Filter

namespace Erdos361.Row24

open Shared

/-- The lower part of the packing band is covered by the sliver, wedge and R. -/
theorem holds_of_upper_packing
    (hUpper : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → (∀ᶠ n in U, ¬ 11 ∣ n) →
      61 / 140 ≤ s → s ≤ 4 / 9 → (18 - 24 * s) / 77 < a →
      a < min ((24 * s - 7) / 33) (27 / 250) → AboveX7 a s → P s ≤ (5 * s - 1) / 11) :
    (⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩ : MiddleRow).Holds := by
  apply holds_of_packing
  intro U S P a s hP h420 h11 hs₀ hs₁ ha₀ ha₁
  rcases le_or_gt a ((4 * s - 1) / 8) with hsli | hsli
  · exact profile_le_sliver hP h420 hs₁ ha₀.le hsli
  rcases x7_classify hs₀ hs₁ ha₀.le hsli.le with hUpper' | ⟨hred, hw | hR⟩
  · exact hUpper U S P a s hP h420 h11 hs₀ hs₁ ha₀ ha₁ hUpper'
  · exact profile_le_x7_wedge hP h420 hs₀ hs₁ ha₀.le (ha₁.le.trans (min_le_left _ _))
      (ha₁.le.trans (min_le_right _ _)) hsli.le hred hw
  · exact profile_le_x7_R hP h420 hs₀ hs₁ ha₀.le (ha₁.le.trans (min_le_left _ _))
      (ha₁.le.trans (min_le_right _ _)) hsli.le hred hR

end Erdos361.Row24
