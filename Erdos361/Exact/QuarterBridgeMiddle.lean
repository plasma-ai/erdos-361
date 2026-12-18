module

public import Erdos361.Exact.QuarterBridgeParity
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith

/-! # The middle window above a prefix filling one parity -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

theorem quarter_bridge_middle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b s : ℝ} {y : ℕ → ℕ} {ρ : ZMod 2}
    (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n)
    (haE : a < (9 * s - 2) / 14)
    (haB : a < (4 - 3 * s) / 20) (hy : IsActualPeriod U S y b)
    (hb : b = s - 2 * a) (hb' : 6 * b ≤ 1) (hw : b - a = 2 * P b)
    (hmid : P (s - a) = 3 * s / 4 - 2 * a)
    (hgap : P (1 / 2 - a) = P (1 / 2 - b))
    (hfill : ∀ k : ℕ, 2 ≤ k → QuarterBridgeFill U S (k * a) (k * b) (k * ρ)) :
    False := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  have h₁ := growthLimit hP.toIsProfile hy (by decide : 1 ≤ 1) 1
    (bot := 1 / 2 - 2 * b) (top := 1 / 2 - b - a) (by linarith) (by linarith)
  have h₂ := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 1) 1
    (bot := 1 / 2 - b - a) (top := 1 / 2 - 2 * a) (by linarith) (by linarith)
  simp only [Nat.cast_one, one_mul, sub_add_cancel] at h₁ h₂
  rw [show 1 / 2 - b - a + b = 1 / 2 - a by ring,
    show 1 / 2 - 2 * b + b = 1 / 2 - b by ring] at h₁
  rw [show 1 / 2 - 2 * a + a = 1 / 2 - a by ring] at h₂
  have he := quarter_bridge_half (t := b) (u := 1 / 2 - 2 * b) hP hev (hfill 6 (by decide))
    (by linarith) (by linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  have ho := quarter_bridge_half (t := 1 / 2 - 2 * a) (u := s - a) hP hev (hfill 5 (by decide))
    (by linarith) (by linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  linarith

end Erdos361.Reciprocal
