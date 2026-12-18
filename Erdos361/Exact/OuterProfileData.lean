module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Outer.Bands.ScalarRows

/-! # Competitive prefixes on the open bands below one sixth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The last prime tested in a band. -/
def outerPrimeLimit (k : ℕ) : ℕ :=
  if k ≤ 9 then 2 * k + 1 else 2 * k - 3

structure OuterProfileData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) (k : ℕ) : Prop where
  hP : StandingProfile U S P a
  hk : 6 ≤ k
  hd : ∀ᶠ n : ℕ in U, ∀ i : ℕ, 0 < i → i ≤ k + 1 → i ∣ n
  hx : ∀ᶠ n in U, 0 < leastPositive (S n)
  hl : 1 / ((k : ℝ) + 1) < s
  hu : s < 1 / (k : ℝ)
  ha : 0 ≤ a
  hs : a ≤ s
  hm : bandBase k s ≤ P s
  hj : bandBaseline k ≤ P (bandJoin k)
  hmul : ∀ q : ℕ, k + 2 ≤ q → q ≤ k + 3 →
    (∀ᶠ n : ℕ in U, ¬ q ∣ n) → s / q ≤ P s
  hprime : ∀ p : ℕ, p.Prime → k + 2 ≤ p → p ≤ outerPrimeLimit k →
    (∀ᶠ n : ℕ in U, ¬ p ∣ n) → (2 * s - 1 / ((p : ℝ) - 1)) / p ≤ P s

def OuterGcd (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) : Prop :=
  ∀ᶠ n in U, (prefixMembers (S n) ⌊s * n⌋₊).gcd id = 1

def OuterProfileTwo (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) (k : ℕ) : Prop :=
  ∃ (e : ℕ) (u : ZMod e), k + 2 ≤ e ∧ e ≤ outerPrimeLimit k ∧ IsUnit u ∧
    ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
      rowResidues (S n) e ⌊s * n⌋₊ = {0, u}

/-- Either the limiting span permits a direct lattice argument or
the trim estimate applies. The first four bands have separate thresholds. -/
def OuterLargeScale (k : ℕ) (a s : ℝ) : Prop :=
  (k ≤ 9 ∧ ((k : ℝ) + 3 - ((k + 1) / 2 : ℕ)) * bandBaseline k < a) ∨
  (10 ≤ k ∧ (s + bandBase k s) ^ 2 - bandBase k s ≤ a ^ 2) ∨
  (18 ≤ k ∧ ∃ A : ℝ, 2 * bandBaseline k ≤ A ∧ A ≤ a ∧
    2 * (k : ℝ) + 4 < (A / bandBaseline k) ^ 2 -
      (if k < 28 then 3 / 2 else 1) * (A / bandBaseline k))

/-- The four rows of the table and the odd progression at a join. -/
def OuterProfileShape (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (s : ℝ) (k : ℕ) : Prop :=
  (bandJoin k ≤ s ∧ P s = s - 1 / ((k : ℝ) + 1) ∧ P (1 / ((k : ℝ) + 1)) = 0) ∨
  (s ≤ bandJoin k ∧ (∀ᶠ n : ℕ in U, k + 2 ∣ n) ∧ P s = bandBaseline k ∧
    P (1 / ((k : ℝ) + 1)) - P (1 / ((k : ℝ) + 2)) = bandBaseline k) ∨
  (∃ q : ℕ, k + 2 ≤ q ∧ q ≤ k + 3 ∧ ¬ q.Prime ∧
    (∀ᶠ n : ℕ in U, leastNondivisor n = q) ∧ P s = s / q ∧
    ∃ μ lam : ZMod q → ℝ, LabelProfile U S s q μ lam ∧ μ 0 = s) ∨
  (∃ p : ℕ, p.Prime ∧ k + 2 ≤ p ∧ p ≤ outerPrimeLimit k ∧
    (∀ᶠ n : ℕ in U, ¬ p ∣ n) ∧ P s = (2 * s - 1 / ((p : ℝ) - 1)) / p ∧
    ∃ μ lam : ZMod p → ℝ, LabelProfile U S s p μ lam ∧ μ 0 = s) ∨
  (s = bandJoin k ∧ 2 ∣ k ∧ (∀ᶠ n : ℕ in U, k + 2 ∣ n) ∧ P s = bandBaseline k ∧
    ∃ μ lam : ZMod 2 → ℝ, LabelProfile U S s 2 μ lam ∧ μ 1 = 2 * bandBaseline k ∧
      1 / ((k : ℝ) + 2) ≤ lam 1)

end Erdos361.Reciprocal
