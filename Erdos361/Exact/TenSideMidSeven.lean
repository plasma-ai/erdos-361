module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Certificates.Row26Left.Sevenfold
import Erdos361.Certificates.T5bSevenfold.High4620
import Erdos361.UpperBound.Rows.Row26.LeftSevenfold
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sevenfold bounds on the left of the order-thirteen ramp

At the left endpoint, use the same ranks and witnesses with the
counting cutoff shortened to 133/440. Both checks pass at a benchmark
strictly below 3/55. Above this endpoint monotonicity suffices.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Row26Left Certificates.T5bSevenfold

private def leftSeven (G : Spec) : Spec :=
  { G with cutoff := NQ.ofFrac 133 440, bench := NQ.ofFrac 29999 550000 }

private theorem leftSeven_intermediate :
    (leftSeven high4620).closedRemoved high4620Exact high4620Removed high4620Cases = true := by
  decide +kernel

private theorem leftSeven_shell :
    (leftSeven sevenShell4620).closed sevenShell4620Exact sevenShell4620Cases = true := by
  decide +kernel

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- The fourth displaced window through the first five-window interval. -/
theorem ten_side_mid_seven_intermediate (D : TenSideMidRamp U S P a s) (hs : s ≤ 7 / 23)
    (ha₀ : 1 / 25 ≤ a) (ha₁ : a ≤ 421 / 10000)
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 4 / 25) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ 37 / 250 * a := by
  rcases eq_or_lt_of_le D.hl with h | h
  · have h' := T5b.sevenfoldGateRemoved leftSeven_intermediate D.hP D.hS
      (by norm_num [leftSeven, high4620, NQ.val_ofFrac]; exact ha₀)
      (by norm_num [leftSeven, high4620, NQ.val_ofFrac]; exact ha₁)
      (by norm_num [leftSeven, high4620, NQ.val_ofFrac]; rw [h]; linarith [D.hm]) ht
      (by norm_num [leftSeven, high4620, NQ.val_ofFrac]; linarith) hbudget
      (fun _ _ _ he => by simp [leftSeven, high4620] at he)
    simpa only [leftSeven, high4620, Nat.cast_ofNat] using h'
  · exact Row26.sevenWindowIntermediate D.hP D.hS ha₀ ha₁
      (by linarith [D.hm, profile_monotone D.hP.toIsProfile hs]) ht hcap hbudget

/-- The third displaced window through the sevenfold shell. -/
theorem ten_side_mid_seven_shell (D : TenSideMidRamp U S P a s) (hs : s ≤ 7 / 23)
    (ha₀ : 107 / 2000 ≤ a) (ha₁ : a ≤ 91 / 1650)
    (ht : 0 ≤ t) (hcap : t ≤ 7 / 23 - 3 * (107 / 2000)) (hbudget : 7 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 6 := by
  rcases eq_or_lt_of_le D.hl with h | h
  · have h' := T5b.sevenfoldGate leftSeven_shell D.hP D.hS
      (by norm_num [leftSeven, sevenShell4620, NQ.val_ofFrac]; exact ha₀)
      (by norm_num [leftSeven, sevenShell4620, NQ.val_ofFrac]; exact ha₁)
      (by norm_num [leftSeven, sevenShell4620, NQ.val_ofFrac]; rw [h]; linarith [D.hm]) ht
      (by norm_num [leftSeven, sevenShell4620, NQ.val_ofFrac]; linarith) hbudget
      (fun _ _ _ he => by simp [leftSeven, sevenShell4620] at he)
    norm_num [leftSeven, sevenShell4620] at h'
    linarith
  · exact Row26.sevenWindowShell D.hP D.hS ha₀ ha₁
      (by linarith [D.hm, profile_monotone D.hP.toIsProfile hs]) ht hcap hbudget

end Erdos361.Reciprocal
