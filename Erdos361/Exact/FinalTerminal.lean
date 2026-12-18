module

public import Erdos361.Exact.FinalTerminalLight
public import Erdos361.Exact.FinalTerminalUnit
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith

/-!
# Strictness at 37/84 for terminal minimum scales

The light donor can survive only as a full lower quarter, which the
unit-step argument excludes along with the heavy donors.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- On multiples of 420 a minimum from 17/133 up to but excluding one
seventh gives a strict bound at the second switch. -/
theorem final_terminal (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a < 1 / 7) : P (37 / 84) < 3 / 28 := by
  by_contra! hm
  apply final_terminal_unit hP h420 ha₁ ha₂ hm
  rcases lt_or_ge ((1 - 7 * a) / 12) (P (a + (1 - 7 * a) / 3)) with hp | hp
  · exact Or.inl hp
  have hentry := A5.entry hP h420 (by linarith) (by linarith)
  rw [show (1 - 4 * a) / 3 = a + (1 - 7 * a) / 3 by ring] at hentry
  have hr := reflectedShell_minimum hP (by linarith) 1 (t := (1 + 2 * a) / 3)
    (s := 37 / 84) (by linarith) (by linarith)
  push_cast at hr
  have ha : a ≤ 19 / 140 := by
    rcases le_max_iff.mp hr with h | h <;> linarith
  exact Or.inr (final_terminal_light hP h420 ha₁ ha hm hp)

end Erdos361.Reciprocal
