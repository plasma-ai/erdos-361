module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.RampShapeShift
import Mathlib.Tactic.Linarith

/-!
# Extending a supporting line at zero minimum scale

A profile with zero minimum scale has nondecreasing increments. An
affine upper bound up to a point of equality therefore gives the same
line as a lower bound on the opposite side of that point.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s b t q r : ℝ}

/-- A right-hand upper bound gives a lower bound at every earlier cutoff. -/
theorem zero_affine_left (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hs : s < b)
    (hupper : ∀ u : ℝ, s ≤ u → u ≤ b → P u ≤ q * u + r)
    (hmass : q * s + r ≤ P s) (ht : 0 ≤ t) (hts : t ≤ s) : q * t + r ≤ P t := by
  have hstep {x z : ℝ} (hx₀ : 0 ≤ x) (hxs : x ≤ s) (hz₀ : 0 ≤ z) (hz : z ≤ b - s)
      (hm : q * (x + z) + r ≤ P (x + z)) : q * x + r ≤ P x := by
    have h := ramp_shift hP hx hx₀ hxs hz₀
    linarith only [h, hm, hmass, hupper (s + z) (by linarith) (by linarith)]
  obtain ⟨k, hk⟩ := exists_nat_gt ((s - t) / (b - s))
  have hb := ((div_lt_iff₀ (sub_pos.mpr hs)).mp hk).le
  clear hk
  induction k generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hb
    rwa [show t = s by linarith]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    by_cases h : s - t ≤ b - s
    · exact hstep ht hts (sub_nonneg.mpr hts) h (by rwa [add_sub_cancel])
    · exact hstep ht hts (sub_nonneg.mpr hs.le) le_rfl
        (ih (by linarith) (by linarith) (by linarith))

/-- A left-hand upper bound gives a lower bound at every later cutoff. -/
theorem zero_affine_right (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hb₀ : 0 ≤ b) (hs : b < s)
    (hupper : ∀ u : ℝ, b ≤ u → u ≤ s → P u ≤ q * u + r)
    (hmass : q * s + r ≤ P s) (hts : s ≤ t) : q * t + r ≤ P t := by
  have hstep {x z : ℝ} (hxs : s ≤ x) (hz₀ : 0 ≤ z) (hz : z ≤ s - b)
      (hm : q * x + r ≤ P x) : q * (x + z) + r ≤ P (x + z) := by
    have h := ramp_shift (x := s - z) (y := x) hP hx (by linarith) (by linarith) hz₀
    rw [sub_add_cancel] at h
    linarith only [h, hm, hmass, hupper (s - z) (by linarith) (by linarith)]
  obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / (s - b))
  have hb := ((div_lt_iff₀ (sub_pos.mpr hs)).mp hk).le
  clear hk
  induction k generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hb
    rwa [show t = s by linarith]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    by_cases h : t - s ≤ s - b
    · simpa only [add_sub_cancel] using hstep le_rfl (sub_nonneg.mpr hts) h hmass
    · have ht : s ≤ t - (s - b) := by linarith
      simpa only [sub_add_cancel] using hstep ht (sub_nonneg.mpr hs.le) le_rfl
        (ih ht (by linarith))

end Erdos361.Reciprocal
