module

public import Erdos361.UpperBound.Anchors.A15.Statement
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-window exterior strip at the geometric join -/

@[expose] public section

open Filter

namespace Erdos361.A15

/-- On `[S/3, 2B]` the doubled top pair exhausts the prefix, since the portion
through `S - 2a` lies below the least-positive scale. -/
theorem exteriorPair (hdouble : DoubledGate) :
    ScaledPrefixBound 420 (921 / 3080) (3 / 56) ((921 / 3080) / 3) (3 / 28) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hao hah hex
  have hbase : (27 / 1000 : ℝ) ≤ a := by linarith
  have hgate := hdouble U S P a hP hS hex hbase
  have ht0 : (0 : ℝ) ≤ 921 / 3080 - a := by linarith
  have ht1 : (921 / 3080 : ℝ) - a ≤ 921 / 3080 := by linarith
  have hbudget : 2 * ((921 / 3080 : ℝ) + (921 / 3080 - a)) ≤ 1 + a := by linarith
  have hpair := hgate (921 / 3080) (921 / 3080 - a) (by norm_num) le_rfl ht0 ht1 hbudget
  have hzero : P (921 / 3080 - a - a) = 0 :=
    Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
  unfold windowMass at hpair
  rw [hzero] at hpair
  linarith

end Erdos361.A15
