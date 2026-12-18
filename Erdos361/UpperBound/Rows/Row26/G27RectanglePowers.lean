module

public import Erdos361.UpperBound.Rows.Row26.Basic

import Erdos361.Certificates.Row26Left.Sevenfold
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Pure-power rows in the right Apéry rectangles -/

@[expose] public section

open Filter

namespace Erdos361.G27

open Shared Certificates Certificates.Row26Left Certificates.T5bSevenfold

private def rectangleSevenEarly : Spec :=
  ⟨4620, 4, 25, NQ.ofFrac 7 250, NQ.ofFrac 3 100, NQ.ofFrac 11 36,
    NQ.ofFrac 619 4500, NQ.ofFrac 33 598, []⟩

private def rectangleSevenLate : Spec :=
  ⟨4620, 4, 25, NQ.ofFrac 77 2000, NQ.ofFrac 1 25, NQ.ofFrac 11 36,
    NQ.ofFrac 341 2250, NQ.ofFrac 33 598, []⟩

private theorem rectangleSevenEarly_ok :
    rectangleSevenEarly.closed sevenEarlyExact sevenEarlyCases = true := by decide +kernel

private theorem rectangleSevenLate_ok :
    rectangleSevenLate.closed sevenRectanglesTopExact sevenRectanglesTopCases = true := by decide +kernel

private theorem rectangleSeven_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hex : Row26.bound s < P s) : 33 / 598 < P (11 / 36) := by
  have hmono := profile_monotone hP.toIsProfile hs₁
  unfold Row26.bound at hex
  linarith

/-- The first small sevenfold row uses the sixth displaced window. -/
theorem rectangle_seven_early {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 3 / 100) (hex : Row26.bound s < P s)
    (ht : 0 ≤ t) (htcap : t ≤ 619 / 4500) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ (4 / 25) * a := by
  have h := T5b.sevenfoldGate rectangleSevenEarly_ok hP hclass
    (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using ha₀)
    (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using ha₁)
    (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using rectangleSeven_excess hP hs₀ hs₁ hex)
    ht (by simpa [rectangleSevenEarly, NQ.val_ofFrac] using htcap) hbudget
    (fun _ _ _ he => by simp [rectangleSevenEarly] at he)
  norm_num [rectangleSevenEarly] at h
  linarith

/-- The later sevenfold rows use the fourth or a smaller displaced window. -/
theorem rectangle_seven_late {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 77 / 2000 ≤ a) (ha₁ : a ≤ 1 / 25) (hex : Row26.bound s < P s)
    (ht : 0 ≤ t) (htcap : t ≤ 341 / 2250) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ (4 / 25) * a := by
  have h := T5b.sevenfoldGate rectangleSevenLate_ok hP hclass
    (by simpa [rectangleSevenLate, NQ.val_ofFrac] using ha₀)
    (by simpa [rectangleSevenLate, NQ.val_ofFrac] using ha₁)
    (by simpa [rectangleSevenLate, NQ.val_ofFrac] using rectangleSeven_excess hP hs₀ hs₁ hex)
    ht (by simpa [rectangleSevenLate, NQ.val_ofFrac] using htcap) hbudget
    (fun _ _ _ he => by simp [rectangleSevenLate] at he)
  norm_num [rectangleSevenLate] at h
  linarith

end Erdos361.G27
