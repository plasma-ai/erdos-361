module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row25.Assembly

/-! # Profiles attaining the order-thirteen bound on the fourth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A profile attaining the benchmark without saturation in the zero label. -/
structure FourthThirteenData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)
  hn : ∀ᶠ n in U, ¬13 ∣ n
  ha : 0 ≤ a
  hu : a < 1 / 10
  hl : 41 / 180 ≤ s
  hr : s ≤ 47 / 200
  hm : P s = Row25.bound s
  hmiss : ¬ ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s

end Erdos361.Reciprocal
