module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Scaled

/-! # All-420 inputs at the geometric join

The inputs of Row 20 that come from the all-420 parts of the proof at `921/3080`.
The doubled gate and high-scale bounds refer to the same standing profile and
arithmetic class as the moving row.
-/

@[expose] public section

open Filter

namespace Erdos361.A15

/-- The doubled-pair gate at the fixed physical counting cutoff. -/
def DoubledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    3 / 56 < P (921 / 3080) → 27 / 1000 ≤ a →
    WindowPairCapUpTo P a (921 / 3080)

/-- The high-scale join through the beginning of the exterior range. -/
def HighScaleBound : Prop :=
  ScaledPrefixBound 420 (921 / 3080) (3 / 56) (1223 / 29260) (151 / 2310)

/-- The high-scale join and the exterior, on the full class of multiples of `420`. -/
def HighAndExteriorBound : Prop :=
  ScaledPrefixBound 420 (921 / 3080) (3 / 56) (1223 / 29260) (921 / 3080)

/-- Glue the high-scale join to an all-420 bound on the exterior scales. -/
theorem highAndExterior_of_bounds (hHigh : HighScaleBound)
    (hExterior : ScaledPrefixBound 420 (921 / 3080) (3 / 56) (151 / 2310) (921 / 3080)) :
    HighAndExteriorBound := by
  apply ScaledPrefixBound.of_cover
  intro a haE haS
  by_cases haH : a ≤ (151 / 2310 : ℝ)
  · exact ⟨_, _, haE, haH, hHigh⟩
  · exact ⟨_, _, le_of_not_ge haH, haS, hExterior⟩

end Erdos361.A15
