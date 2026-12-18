module

public import Erdos361.UpperBound.General.Windows

/-! # Equality on the extended one-third plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- A competitive prefix at positive minimum scale leaves a gap
up to three eighths. -/
structure LongThirdData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)
  hl : 1 / 3 < s
  hu : s < 3 / 8
  ha : 0 < a
  hm : P s = 1 / 12
  hb : P (3 / 8) = 1 / 12

/-- The pair bound is needed at every actual period of positive scale. -/
def LongThirdCap (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ {y : ℕ → ℕ} {Y : ℝ}, IsActualPeriod U S y Y → WindowPairCap P Y

end Erdos361.Reciprocal
