module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Outer.Rows

/-! # Profiles of competitive prefixes on the fifth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Each applicable construction gives a lower bound for the profile.
The two interval bounds give the lower bound at the join. -/
structure FifthProfileData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) : Prop where
  hP : StandingProfile U S P a
  hd : ∀ᶠ n : ℕ in U, 420 ∣ n
  hx : ∀ᶠ n in U, 0 < leastPositive (S n)
  hl : 1 / 6 < s
  hu : s < 1 / 5
  ha : 0 ≤ a
  hs : a ≤ s
  hm : 1 / 42 ≤ P s
  hi : s - 1 / 6 ≤ P s
  hj : 1 / 42 ≤ P (4 / 21)
  h11 : (∀ᶠ n : ℕ in U, ¬ 11 ∣ n) → (2 * s - 1 / 10) / 11 ≤ P s
  h13 : (∀ᶠ n : ℕ in U, ¬ 13 ∣ n) → (3 * s - 1 / 4) / 13 ≤ P s

def FifthGcd (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) : Prop :=
  ∀ᶠ n in U, (prefixMembers (S n) ⌊s * n⌋₊).gcd id = 1

def FifthProfileTwo (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  ∃ (d : ℕ) (u : ZMod d), (d = 8 ∨ d = 9) ∧ IsUnit u ∧
    ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊ = {0, u}

/-- The two intervals, the three modular constructions and the possible
additional support modulo nine at the join. -/
def FifthProfileShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (s : ℝ) : Prop :=
  (P s = s - 1 / 6 ∧ P (1 / 6) = 0) ∨
  (P s = 1 / 42 ∧ P (1 / 6) - P (1 / 7) = 1 / 42) ∨
  (P s = s / 8 ∧ (∀ᶠ n : ℕ in U, ¬ 8 ∣ n) ∧
    ∃ μ lam : ZMod 8 → ℝ, LabelProfile U S s 8 μ lam ∧ μ 0 = s) ∨
  (P s = (2 * s - 1 / 10) / 11 ∧ (∀ᶠ n : ℕ in U, ¬ 11 ∣ n) ∧
    ∃ (r : ZMod 11) (μ lam : ZMod 11 → ℝ), (∀ᶠ n : ℕ in U, (n : ZMod 11) + r = 0) ∧
      LabelProfile U S s 11 μ lam ∧ μ 0 = s ∧ μ r = s - 1 / 10 ∧ 1 / 10 ≤ lam r) ∨
  (P s = (3 * s - 1 / 4) / 13 ∧ (∀ᶠ n : ℕ in U, ¬ 13 ∣ n) ∧
    ∃ (r : ZMod 13) (μ lam : ZMod 13 → ℝ), (∀ᶠ n : ℕ in U, (n : ZMod 13) + r = 0) ∧
      LabelProfile U S s 13 μ lam ∧ μ 0 = s ∧ μ r = s - 1 / 12 ∧ 1 / 12 ≤ lam r) ∨
  (s = 4 / 21 ∧ P s = 1 / 42 ∧ (∀ᶠ n : ℕ in U, ¬ 9 ∣ n) ∧
    ∃ (r : ZMod 9) (μ lam : ZMod 9 → ℝ), (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
      LabelProfile U S s 9 μ lam ∧ μ 0 = s ∧ μ r = s - 1 / 6 ∧ 1 / 6 ≤ lam r)

end Erdos361.Reciprocal
