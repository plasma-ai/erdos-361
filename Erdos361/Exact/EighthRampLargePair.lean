module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T7.Cap420
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Paired windows for large minima on the order-eleven ramp above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A strict excess at the anchor gives the full pair cap at the minimum period. -/
theorem eighth_ramp_large_pair (D : EighthRampData U S P a s)
    (hT : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a) : WindowPairCap P a := by
  have hy := leastPositive_actualPeriod D.hP (show 0 < a by linarith)
  intro u v hu hv hbudget
  have h := T7.cap420 U S P a _ a D.hP D.hD hT ha hy u v hu hv
  rwa [max_eq_left (by linarith : u + v - (1 + a) / 2 ≤ 0), add_zero] at h

/-- The third window contains the entire donor prefix. Pairing with
it bounds each of the other two windows separately. -/
theorem eighth_ramp_middle_pairs (D : EighthRampData U S P a s)
    (hT : 1 / 12 < P (23 / 60))
    (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a) (ha₂ : a ≤ s / 3) :
    windowMass P a (s - a) ≤ a / 4 ∧
      windowMass P a s + P (s - 2 * a) ≤ a / 2 ∧
      windowMass P a (s - a) + P (s - 2 * a) ≤ a / 2 := by
  have hl := D.hl
  have hu := D.hu
  have hcap := eighth_ramp_large_pair D hT (by linarith)
  have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (s - 2 * a - a) (by linarith)
  have hbottom : windowMass P a (s - 2 * a) = P (s - 2 * a) := by
    rw [windowMass, hzero, sub_zero]
  rw [← hbottom]
  refine ⟨?_, hcap _ _ (by linarith) (by linarith) (by linarith),
    hcap _ _ (by linarith) (by linarith) (by linarith)⟩
  linarith only [hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)]

end Erdos361.Reciprocal
