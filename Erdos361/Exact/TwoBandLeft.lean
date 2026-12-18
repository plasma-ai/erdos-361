module

public import Erdos361.Exact.TwoBandLeftCorrection
import Erdos361.Exact.TwoBandLeftProfile
import Erdos361.Exact.FirstPlateauSmall
import Erdos361.Exact.FirstPlateauProfile
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Exact counts from the first transition through two sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Equality forces equality at 79/280 by counting the available sites
between the cutoffs. Reflection excludes the order-four case above it. -/
theorem two_band_left_control {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7) :
    TwoBandLeftControl s := by
  intro U S P a hP hS ha hm
  have hsub := Shared.profile_sub_le hP.toIsProfile hl
  have hb := (first_plateau_mass (s := 79 / 280) hP hS le_rfl (by linarith)).1
  have he : P s = s - 13 / 56 := by linarith
  refine ⟨he, ?_⟩
  rcases two_band_left_profile hP hS (first_plateau_small hP hS ha hb) hb with h | h
  · have hc := two_band_reflection hP hS h hu
    exact Or.inr ⟨by linarith, first_plateau_large hP (by linarith) (by linarith) h hb⟩
  exact Or.inl h.2

/-- The two columns may choose different witnesses at the left endpoint. -/
theorem two_band_left_moving {s : ℝ} (hl : 79 / 280 ≤ s) (hu : s ≤ 2 / 7)
    {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n →
      intervalMaximumSize (M n) n = twoBandLeftLow s (M n) n ∧
      intervalMaximumSize (n - M n - 1) n = twoBandLeftHigh s (M n) n :=
  two_band_left_exact hl hu (two_band_left_control hl hu) hM

end Erdos361.Reciprocal
