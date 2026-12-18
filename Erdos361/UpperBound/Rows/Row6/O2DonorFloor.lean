module

public import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Row 6 donor floor on the upper part of O2

Above `32/315`, the consecutive triple leaves at most `a` outside the donor through `37/84 - 3a`.
Through `5/48`, strict excess forces positive donor mass and excludes donors with `d k ≥ 8`. -/

@[expose] public section

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The upper part of O2 has at most `a` outside the donor. -/
theorem o2_profile_le_donor_add_scale (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 32 / 315 < a) (ha₂ : a ≤ 16 / 147) :
    P (37 / 84) ≤ P (37 / 84 - 3 * a) + a := by
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have h := consecutiveTriple hP h420 (s := 37 / 84) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero] at h
  rw [show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
    show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring] at h
  linarith

/-- A donor with `d k ≥ 8` through `5/48` leaves the total mass at most `3/28`. -/
theorem profile_le_o2_of_large_product (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 32 / 315 < a) (ha₂ : a ≤ 5 / 48)
    {d k : ℕ} (hdk : 8 ≤ d * k)
    (hspan : (d : ℝ) * k * P (37 / 84 - 3 * a) ≤ 37 / 84 - 4 * a) : P (37 / 84) ≤ 3 / 28 := by
  have h := o2_profile_le_donor_add_scale hP hclass ha₁ (by linarith)
  have hdk' : (8 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hdk
  have hcap := (mul_le_mul_of_nonneg_right hdk'
    (Shared.profile_nonneg hP.toIsProfile (37 / 84 - 3 * a))).trans hspan
  linarith

end Erdos361.Row6
