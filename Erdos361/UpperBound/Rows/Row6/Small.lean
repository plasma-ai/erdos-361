module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row6Small.Cover
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Rows.Row6.Short
import Erdos361.UpperBound.Rows.Row6.ShortPrefix
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Row 6 at the small scales

For a least scale `1/200 ≤ a ≤ 1/24`, every multiple `p x_n` of the least member is an actual
period of scale `p a`. The single-window bound and the window monotonicity at these periods, the
truncated pair caps of the small-scale classes, the Lev prefix and the profile bounds are the
rows of the small-scale cells, which bound `P(37/84)` by `3/28`. -/

@[expose] public section

open Filter

namespace Erdos361.Row6

/-- **Row 6 at the small scales.** On multiples of `4620`, a least scale `1/200 ≤ a ≤ 1/24`
gives `P(37/84) ≤ 3/28`. -/
theorem profile_le_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 1 / 200 ≤ a)
    (ha' : a ≤ 1 / 24) : P (37 / 84) ≤ 3 / 28 := by
  by_contra! hexcess
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  -- Every multiple `p x_n` is an actual period of scale `p a`.
  have hper (p : ℕ) (hp : 1 ≤ p) :
      IsActualPeriod U S (fun n => p * leastPositive (S n)) (p * a) :=
    isActualPeriod_mul hx hp
  apply hexcess.not_ge
  refine Certificates.Row6Small.profile_le_of_smallRows ha ha'
    ⟨fun t ht => Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale t ht,
      Shared.profile_monotone hP.toIsProfile, fun t t' h => Shared.profile_sub_le hP.toIsProfile h,
      fun t ht => shortPrefix_le hP hclass hexcess ht, fun p t hp ht h2 => ?_,
      fun p t t' hp h => (Shared.windowMassBounds U S P _ _ hP.toIsProfile (hper p hp)).1 h, ?_⟩
  · -- A single window of the period `p a`, as two equal slots.
    have h := Shared.twoSlots U S P a _ _ hP (hper p hp) t t ht ht (by linarith)
    simp only [windowMass] at h
    linarith
  · -- The pair cap of a small-scale class at the period `p a`.
    rintro ⟨l, C⟩ hlC hla p u v hp hp₁ hu hv huv
    simpa only [windowMass] using smallPairCap hP hclass hexcess hlC hla (hper p hp) hp₁ hu hv huv

end Erdos361.Row6
