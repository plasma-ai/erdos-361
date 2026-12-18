module

public import Erdos361.Certificates.T7Windows.Sound
public import Erdos361.UpperBound.Rows.Row22.WindowRows
public import Erdos361.UpperBound.Rows.Row5.Small
public import Erdos361.UpperBound.Rows.Row5.TruncatedPairCap
public import Erdos361.UpperBound.Rows.T7.WindowLev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The physical rows and endpoint comparisons for the small Row 5 windows -/

@[expose] public section

open Filter

namespace Erdos361.Row5

open Shared Certificates

/-- The fixed-cutoff bound on a closed interval of minimum scales. -/
def SmallWindowRange (lo hi : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → lo ≤ a → a ≤ hi → P (59 / 140) ≤ 1 / 10

theorem SmallWindowRange.join {lo split hi : ℝ}
    (hlo : SmallWindowRange lo split) (hhi : SmallWindowRange split hi) : SmallWindowRange lo hi := by
  intro U S P a hP hclass ha₀ ha₁
  rcases le_total a split with h | h
  · exact hlo hP hclass ha₀ h
  · exact hhi hP hclass h ha₁

/-- A checked rational upper bound for the Lev cost at a positive height. -/
theorem windowLev_corner_le {t B : NQ} (ht : 0 < (t.val : ℝ))
    (hindex : T7Windows.Kernel.levIndexOK t (NQ.ofNat 1) = true)
    (hbound : NQ.le (NQ.max (T7Windows.Kernel.levQ t (NQ.ofNat 1)) (NQ.divNat t 16)) B = true) :
    T7.windowLev t.val ≤ B.val := by
  have h : ((NQ.max (T7Windows.Kernel.levQ t (NQ.ofNat 1)) (NQ.divNat t 16)).val : ℝ) ≤ B.val :=
    Rat.cast_le.mpr ((NQ.le_iff _ _).mp hbound)
  rw [NQ.val_max, NQ.val_divNat, Rat.cast_max, Rat.cast_div, Rat.cast_natCast,
    T7Windows.val_levQ ht hindex] at h
  simpa [T7.windowLev, ht, NQ.val_ofNat] using h

/-- Interpolate the checked Lev costs at the endpoints of an affine height. -/
theorem windowLev_affine_le {x y θ b₀ b₁ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (h₀ : T7.windowLev x ≤ b₀) (h₁ : T7.windowLev y ≤ b₁) :
    T7.windowLev (θ * x + (1 - θ) * y) ≤ θ * b₀ + (1 - θ) * b₁ :=
  (T7.windowLev_mix hθ₀ hθ₁).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₀ hθ₀) (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ₁)))

/-- Interpolate the positive part of an affine height. -/
theorem positivePart_mix {x y θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    max 0 (θ * x + (1 - θ) * y) ≤ θ * max 0 x + (1 - θ) * max 0 y :=
  max_le (add_nonneg (mul_nonneg hθ₀ (le_max_left _ _))
    (mul_nonneg (sub_nonneg.mpr hθ₁) (le_max_left _ _)))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ₀)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hθ₁)))

/-- An individual window has no more mass than the sites above the least positive element. -/
theorem windowMass_le_site {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) : windowMass P a t ≤ max 0 (t - a) := by
  unfold windowMass
  linarith only [Row22.windowPrefix_le_site (t := t) hP, profile_nonneg hP.toIsProfile (t - a)]

end Erdos361.Row5
