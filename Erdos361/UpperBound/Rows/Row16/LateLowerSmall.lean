module

public import Erdos361.UpperBound.Rows.Row16.FloorSmall
import Erdos361.UpperBound.Rows.Row16.FloorSaturatedSmall
import Erdos361.UpperBound.Rows.Row16.FloorSaturatedFinite
import Erdos361.UpperBound.Rows.Row16.FloorSaturatedLarge
import Erdos361.UpperBound.Rows.Row16.FloorRetained
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # The floor-rounded small-minimum strip of Row 16 -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- All actual least-period scales through `17/200` satisfy the Row 16 ramp
at cutoffs from `8/27` through `256/825`. -/
theorem late_lower_small_scaled {s : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 (17 / 200) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ ha hex
  have h60 : ∀ᶠ n in U, 60 ∣ n := hS.mono fun _ h => h.1
  apply hex.not_ge
  apply floor_small_profile_of_saturated hP hS hs₀ hs₁ ha
  · intro _ e b C he hodd hno hb₀ hC₀ hcard hmiss hb htail
    by_cases hLarge : 43 ≤ e
    · exact (floor_saturated_large_profile hP h60 hLarge hs₀ hs₁ ha hb hC₀ hcard hmiss htail).le
    · by_cases hFinite : 11 ≤ e
      · exact floor_saturated_finite_profile hP h60 hFinite (lt_of_not_ge hLarge)
          hodd hno hs₀ hs₁ ha hb hC₀ hcard hmiss htail
      · have hSmall : e = 7 ∨ e = 9 := by obtain ⟨k, hk⟩ := hodd; omega
        exact floor_saturated_small_profile hP h60 hSmall hs₀ hs₁ ha hb hb₀ hC₀ hcard hmiss htail
  · intro hEx A hA
    exact floor_retained_prefix hP h60 hs₀ (by linarith only [hs₁]) hA.1 hA.2 hEx

end Erdos361.Row16
