module

public import Erdos361.UpperBound.General.Windows

/-! # Interior cutoffs on the rise to two fifths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The rise starts earlier when the target is also divisible by eleven. -/
def FifthRiseRange (s : ℝ) (n : ℕ) : Prop :=
  420 ∣ n ∧ (27 / 70 < s ∨ 11 ∣ n)

/-- The point r is interior to a full interval of the profile. -/
structure FifthRiseData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a r s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)
  hl : 23 / 60 < r
  hu : r < s
  hs : s < 2 / 5
  hr : r < 29 / 75
  ha : 0 < a
  hm : P r = r - 3 / 10
  hfull : P s = s - 3 / 10
  hleft : ∃ c : ℝ, 23 / 60 ≤ c ∧ c < r ∧ P c = c - 3 / 10

end Erdos361.Reciprocal
