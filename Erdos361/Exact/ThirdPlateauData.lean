module

public import Erdos361.UpperBound.Shared.Basic

/-! # The gap above a competitive prefix on the one-third plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At a positive minimum scale equality at the moving cutoff
leaves the profile constant up to thirteen thirty-sixths. -/
structure ThirdPlateauData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)
  hl : 1 / 3 < s
  hu : s < 13 / 36
  ha : 0 < a
  hm : P s = 1 / 12
  hb : P (13 / 36) = 1 / 12

end Erdos361.Reciprocal
