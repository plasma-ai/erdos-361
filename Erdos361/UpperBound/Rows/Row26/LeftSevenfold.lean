module

public import Erdos361.UpperBound.Rows.Row26.Basic
import Erdos361.Certificates.Row26Left.Sevenfold
import Erdos361.Certificates.T5bSevenfold.High4620
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sevenfold windows left of `7/23`

The sample and width bounds give four instances of the moving sevenfold gate on multiples of 4620.
-/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates Certificates.Row26Left Certificates.T5bSevenfold

theorem sevenWindowFourth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 77 / 2000 ≤ a) (ha₁ : a ≤ 1 / 25) (hex : 3 / 55 < P (7 / 23))
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 4 * (77 / 2000)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ 4 / 25 * a := by
  have h := T5b.sevenfoldGate sevenRectanglesTop_ok hP hclass
    (by norm_num [sevenRectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [sevenRectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [sevenRectanglesTop, NQ.val_ofFrac]; exact hex) ht
    (by norm_num [sevenRectanglesTop, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [sevenRectanglesTop] at he)
  norm_num [sevenRectanglesTop] at h
  linarith

theorem sevenWindowEarly {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 29 / 1000) (hex : 3 / 55 < P (7 / 23))
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 6 * (7 / 250)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ 4 / 25 * a := by
  have h := T5b.sevenfoldGate sevenEarly_ok hP hclass
    (by norm_num [sevenEarly, NQ.val_ofFrac]; linarith)
    (by norm_num [sevenEarly, NQ.val_ofFrac]; linarith)
    (by norm_num [sevenEarly, NQ.val_ofFrac]; exact hex) ht
    (by norm_num [sevenEarly, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [sevenEarly] at he)
  norm_num [sevenEarly] at h
  linarith

theorem sevenWindowIntermediate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 1 / 25 ≤ a) (ha₁ : a ≤ 421 / 10000) (hex : 3 / 55 < P (7 / 23))
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 4 / 25) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ 37 / 250 * a := by
  have h := T5b.sevenfoldGateRemoved high4620_ok hP hclass
    (by norm_num [high4620, NQ.val_ofFrac]; linarith)
    (by norm_num [high4620, NQ.val_ofFrac]; linarith)
    (by norm_num [high4620, NQ.val_ofFrac]; exact hex) ht
    (by norm_num [high4620, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [high4620] at he)
  norm_num [high4620] at h
  linarith

theorem sevenWindowShell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 107 / 2000 ≤ a) (ha₁ : a ≤ 91 / 1650) (hex : 3 / 55 < P (7 / 23))
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 3 * (107 / 2000)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 6 := by
  have h := T5b.sevenfoldGate sevenShell4620_ok hP hclass
    (by norm_num [sevenShell4620, NQ.val_ofFrac]; linarith)
    (by norm_num [sevenShell4620, NQ.val_ofFrac]; linarith)
    (by norm_num [sevenShell4620, NQ.val_ofFrac]; exact hex) ht
    (by norm_num [sevenShell4620, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [sevenShell4620] at he)
  norm_num [sevenShell4620] at h
  linarith

end Erdos361.Row26
