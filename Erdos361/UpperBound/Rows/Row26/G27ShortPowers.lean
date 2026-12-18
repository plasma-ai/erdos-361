module

public import Erdos361.UpperBound.Rows.Row26.Basic

import Erdos361.Certificates.Row26Left.Sevenfold
import Erdos361.Certificates.T5bMixedSix.Data
import Erdos361.Certificates.T5bSevenfold.High4620
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Window caps for the right short scales

The fourth displaced window uses three sevenfold rates. Its fixed sample is the right cutoff
minus four times the least scale of the band. The support lists from the left gates still
supply the required widths. The mixed sixfold gate uses its same supports and heights with
the lower width total needed to transfer excess back to `7/23`. -/

@[expose] public section

open Filter

namespace Erdos361.G27

open Shared Certificates Certificates.A15Powers Certificates.T5bSevenfold

private def shortSevenEarly : Spec :=
  ⟨4620, 4, 25, NQ.ofFrac 1 25, NQ.ofFrac 43 1050, NQ.ofFrac 11 36,
    NQ.ofFrac 131 900, NQ.ofFrac 33 598, []⟩

private def shortSevenMiddle : Spec :=
  ⟨4620, 3, 20, NQ.ofFrac 43 1050, NQ.ofFrac 21 500, NQ.ofFrac 11 36,
    NQ.ofFrac 893 6300, NQ.ofFrac 33 598, []⟩

private def shortSevenLate : Spec :=
  ⟨4620, 37, 250, NQ.ofFrac 21 500, NQ.ofFrac 2 45, NQ.ofFrac 11 36,
    NQ.ofFrac 619 4500, NQ.ofFrac 33 598, []⟩

private theorem shortSevenEarly_ok :
    shortSevenEarly.closed [9, 16, 18] Certificates.Row26Left.sevenEarlyCases = true := by
  decide +kernel

private theorem shortSevenMiddle_ok :
    shortSevenMiddle.closedRemoved [9, 13, 16, 17, 18, 19, 23] [37] high4620Cases = true := by
  decide +kernel

private theorem shortSevenLate_ok :
    shortSevenLate.closedRemoved [9, 13, 16, 17, 19, 23, 24] [37, 51] high4620Cases = true := by
  decide +kernel

private theorem short_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hex : Row26.bound s < P s) : 33 / 598 < P (11 / 36) := by
  have hm := profile_monotone hP.toIsProfile hs₁
  unfold Row26.bound at hex
  linarith

/-- The seventh power at the fourth displaced window, from `1/25` through `43/1050`. -/
theorem short_seven_early {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 1 / 25 ≤ a) (ha₁ : a ≤ 43 / 1050) (hex : Row26.bound s < P s) :
    windowMass P a (s - 4 * a) ≤ (4 / 25) * a := by
  have h := T5b.sevenfoldGate shortSevenEarly_ok hP hclass
    (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
    (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
    (by simpa [shortSevenEarly, NQ.val_ofFrac] using short_excess hP hs₀ hs₁ hex)
    (by linarith : 0 ≤ s - 4 * a) (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shortSevenEarly] at he)
  norm_num [shortSevenEarly] at h
  linarith

/-- The improved fourth displaced window through `21/500`. -/
theorem short_seven_middle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 43 / 1050 ≤ a) (ha₁ : a ≤ 21 / 500) (hex : Row26.bound s < P s) :
    windowMass P a (s - 4 * a) ≤ (3 / 20) * a := by
  have h := T5b.sevenfoldGateRemoved shortSevenMiddle_ok hP hclass
    (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
    (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
    (by simpa [shortSevenMiddle, NQ.val_ofFrac] using short_excess hP hs₀ hs₁ hex)
    (by linarith : 0 ≤ s - 4 * a) (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shortSevenMiddle] at he)
  norm_num [shortSevenMiddle] at h
  linarith

/-- The fourth displaced window in the late five-window and mixed strips. -/
theorem short_seven_late {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 21 / 500 ≤ a) (ha₁ : a ≤ 2 / 45) (hex : Row26.bound s < P s) :
    windowMass P a (s - 4 * a) ≤ (37 / 250) * a := by
  have h := T5b.sevenfoldGateRemoved shortSevenLate_ok hP hclass
    (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
    (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
    (by simpa [shortSevenLate, NQ.val_ofFrac] using short_excess hP hs₀ hs₁ hex)
    (by linarith : 0 ≤ s - 4 * a) (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
    (by linarith) (fun _ _ _ he => by simp [shortSevenLate] at he)
  norm_num [shortSevenLate] at h
  linarith

private def shortMixedTotal (e : ℕ) : NQ := NQ.ofFrac (27 * e) 500

private theorem shortMixed_ok : T5bMixedSix.mixedCases.all (fun c =>
    supportScoreOK { T5bMixedSix.mixedGate c.1 c.2.1 with total := shortMixedTotal c.1 }
      c.2.2.1 c.2.2.2) = true := by
  decide +kernel

/-- The mixed sixfold window estimate above `43/1000`. -/
theorem short_mixed_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 43 / 1000 ≤ a) (ha₁ : a ≤ 2 / 45)
    (hex : Row26.bound s < P s) :
    2 * windowMass P a (s - 3 * a) + windowMass P a (s - 4 * a) ≤ (14 / 25) * a := by
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hclass.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have hm := profile_sub_le hP.toIsProfile hs₀
  have hbench : 27 / 500 < P (7 / 23) := by unfold Row26.bound at hex; linarith
  refine T5b.mixedSixGate_of_widths shortMixed_ok hP h420 (by linarith) ?_
    (by linarith) (by linarith) (by linarith) (by linarith)
  intro e he
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  norm_num [shortMixedTotal, NQ.val_ofFrac, Nat.cast_mul]
  nlinarith only [mul_lt_mul_of_pos_left hbench he']

end Erdos361.G27
