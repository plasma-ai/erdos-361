module

public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Rows.Row21.Main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-eleven profiles on either side of three tenths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def ElevenSideLeft (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      0 ≤ a → P s = (3 * s - 3 / 10) / 11 →
      ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s

def ElevenSideRight (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      0 ≤ a → P s = (4 * s - 3 / 5) / 11 →
      s = 43 / 140 ∧ P (1 / 4) = 0 ∨
        ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s

end Erdos361.Reciprocal
