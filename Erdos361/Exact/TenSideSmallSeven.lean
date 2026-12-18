module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.Certificates.Row26Left.Sevenfold
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sevenfold windows at equality through seven twenty-thirds

At the left endpoint the mass may be exactly three fifty-fifths.
Check the three support lists against a smaller benchmark so
that the sevenfold comparison also applies there.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Row26Left Certificates.T5bSevenfold

private def strictSeven (G : Spec) : Spec :=
  { G with bench := NQ.ofFrac 29999999 550000000 }

private theorem seven_fourth_check :
    (strictSeven sevenRectanglesTop).closed sevenRectanglesTopExact sevenRectanglesTopCases = true := by
  decide +kernel

private theorem seven_early_check :
    (strictSeven sevenEarly).closed sevenEarlyExact sevenEarlyCases = true := by
  decide +kernel

private theorem seven_shell_check :
    (strictSeven sevenShell4620).closed sevenShell4620Exact sevenShell4620Cases = true := by
  decide +kernel

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

private theorem seven_benchmark (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23) :
    29999999 / 550000000 < P (7 / 23) := by
  linarith only [D.hl, D.hm, profile_monotone D.hP.toIsProfile hs]

theorem ten_side_seven_fourth (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23)
    (ha₀ : 77 / 2000 ≤ a) (ha₁ : a ≤ 1 / 25)
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 4 * (77 / 2000)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ 4 / 25 * a := by
  have h := T5b.sevenfoldGate seven_fourth_check D.hP D.hS
    (by norm_num [strictSeven, sevenRectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [strictSeven, sevenRectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [strictSeven, sevenRectanglesTop, NQ.val_ofFrac]; exact seven_benchmark D hs) ht
    (by norm_num [strictSeven, sevenRectanglesTop, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [strictSeven, sevenRectanglesTop] at he)
  norm_num [strictSeven, sevenRectanglesTop] at h
  linarith

theorem ten_side_seven_early (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23)
    (ha₀ : 7 / 250 ≤ a) (ha₁ : a ≤ 29 / 1000)
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 6 * (7 / 250)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ 4 / 25 * a := by
  have h := T5b.sevenfoldGate seven_early_check D.hP D.hS
    (by norm_num [strictSeven, sevenEarly, NQ.val_ofFrac]; linarith)
    (by norm_num [strictSeven, sevenEarly, NQ.val_ofFrac]; linarith)
    (by norm_num [strictSeven, sevenEarly, NQ.val_ofFrac]; exact seven_benchmark D hs) ht
    (by norm_num [strictSeven, sevenEarly, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [strictSeven, sevenEarly] at he)
  norm_num [strictSeven, sevenEarly] at h
  linarith

theorem ten_side_seven_shell (D : TenSideSmallData U S P a s) (hs : s ≤ 7 / 23)
    (ha₀ : 107 / 2000 ≤ a) (ha₁ : a ≤ 91 / 1650)
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 3 * (107 / 2000)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 6 := by
  have h := T5b.sevenfoldGate seven_shell_check D.hP D.hS
    (by norm_num [strictSeven, sevenShell4620, NQ.val_ofFrac]; linarith)
    (by norm_num [strictSeven, sevenShell4620, NQ.val_ofFrac]; linarith)
    (by norm_num [strictSeven, sevenShell4620, NQ.val_ofFrac]; exact seven_benchmark D hs) ht
    (by norm_num [strictSeven, sevenShell4620, NQ.val_ofFrac]; linarith) hbudget
    (fun _ _ _ he => by simp [strictSeven, sevenShell4620] at he)
  norm_num [strictSeven, sevenShell4620] at h
  linarith

end Erdos361.Reciprocal
