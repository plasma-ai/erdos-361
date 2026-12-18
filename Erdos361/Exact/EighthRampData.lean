module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Statements

/-! # Equality on the order-eleven ramp above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Data for the alternative in which a positive proportion of the
multiples of eleven below the cutoff are missing. -/
structure EighthRampData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hS : ∀ᶠ n in U, 420 ∣ n ∧ ¬11 ∣ n
  hx : ∀ᶠ n in U, 0 < leastPositive (S n)
  hl : 91 / 240 ≤ s
  hu : s ≤ 27 / 70
  ha : 0 ≤ a
  hm : P s = (4 * s - 3 / 5) / 11
  h11 : ∀ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam → μ 0 < s

theorem EighthRampData.hD {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s) : ∀ᶠ n in U, 420 ∣ n :=
  D.hS.mono fun _ hn => hn.1

end Erdos361.Reciprocal
