module

public import Erdos361.UpperBound.Shared.Basic

/-! # Projected windows and the three clusters on the rising order-ten interval -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- One copy of the left endpoint is present in each projected word. -/
def TenRiseProjection (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ t : List ℝ, (∀ z ∈ t, 0 ≤ z ∧ z ≤ 921 / 3080) → 921 / 3080 + t.sum ≤ 1 + a →
    P (921 / 3080) - P (921 / 3080 - a) + (t.map (fun z => P z - P (z - a))).sum ≤ a

/-- The first cluster ends at an actual period. Two gaps separate
this cluster from the next one and the next from the third. -/
def TenRiseClusters (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (b : ℝ) (y : ℕ → ℕ), IsActualPeriod U S y b ∧
    997 / 11000 ≤ a ∧ a ≤ 1022 / 11000 ∧ 1089 / 11000 ≤ b ∧ b ≤ 1104 / 11000 ∧
    P b = P (1983 / 11000) ∧ P (2207 / 11000) = P (2985 / 11000)

end Erdos361.Reciprocal
