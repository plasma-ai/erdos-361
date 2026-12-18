module

public import Erdos361.Exact.EighthJoinData
import all Erdos361.UpperBound.General.ForbiddenScales
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three staggered windows at the switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- Reverse two strings with periods X, Z, X. Reflect the terminal
shell in the target less j given members and k minimum members. -/
theorem eighth_join_four_shell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (hl : 1 / 12 ≤ a)
    {X Z Y : ℝ} {y : ℕ → ℕ} (hX : WindowPairCap P X) (hZ : WindowPairCap P Z)
    (hl' : a ≤ Z) (hm : Z ≤ X) (hu : X ≤ 1 / 10)
    (hy : IsActualPeriod U S y Y) (j k : ℕ) :
    -13 / 60 + (X + Z + j * Y + k * a) / 2 ≤ P (23 / 60 - 2 * X - Z) ∨
    17 / 60 - X - (Z + j * Y + k * a) / 2 ≤ P (23 / 60 - 2 * X - Z) := by
  let s : ℝ := 23 / 60
  let t := (1 + 3 * X + 2 * Z) / 2 - s
  have h₁ := hX s (t - X - Z) (by norm_num [s]) (by unfold t s; linarith)
    (by unfold t; linarith)
  have h₂ := hZ (s - X) (t - X) (by unfold s; linarith) (by unfold t s; linarith)
    (by unfold t; linarith)
  have h₃ := hX (s - X - Z) t (by unfold s; linarith) (by unfold t s; linarith)
    (by unfold t; linarith)
  unfold windowMass at h₁ h₂ h₃
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (t - X - Z - X) (by unfold t s; linarith)] at h₁
  rw [show s - X - Z - X = 23 / 60 - 2 * X - Z by unfold s; linarith] at h₃
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  have hr := shell_signedTarget D.hP.toIsProfile D.hP.omits hy.mem hx.mem
    hy.tendsto hx.tendsto j k (show 0 ≤ t by unfold t s; linarith)
    (show t ≤ s by unfold t s; linarith)
  unfold t s at h₁ h₂ h₃ hr
  rcases le_max_iff.mp hr with h | h
  · left
    linarith only [h, h₁, h₂, h₃, D.hm]
  · right
    linarith only [h, h₁, h₂, h₃, D.hm]

end Erdos361.Reciprocal
