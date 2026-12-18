module

public import Erdos361.Exact.FinalSwitchLower
public import Erdos361.Exact.FinalSwitchProfile
public import Erdos361.Reciprocal.Lower

/-!
# The five possible shapes of a competitive prefix

Both rounded prefixes have the same limiting ratio s. At the two
switches allow all tied shapes before comparing the integer counts.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- Required prefix density, before pairing in the reflected column. -/
noncomputable def finalMass (s : ℝ) (n : ℕ) : ℝ :=
  if 11 ∣ n then max (3 / 28) (s - 1 / 3)
  else max (3 / 28) ((5 * s - 1) / 11)

/-- Both rounding conventions permit bounded loss from the prefix density. -/
def FinalCompetitive (s : ℝ) (n : ℕ) (C : Finset ℕ) : Prop :=
  finalMass s n * n ≤ (C.card : ℝ) + 20

/-- Each alternative specifies a set of sites with at most n/K holes. -/
def FinalDense (s : ℝ) (n N K : ℕ) (C : Finset ℕ) : Prop :=
  ((if 11 ∣ n then s ≤ 37 / 84 else s ≤ 61 / 140) ∧
    K * (Ioc (n / 8) (n / 7) \ C).card ≤ n) ∨
  (11 ∣ n ∧ 37 / 84 ≤ s ∧ K * (Ioc (n / 10) (n / 9) \ C).card ≤ n) ∨
  (11 ∣ n ∧ 37 / 84 ≤ s ∧ K * (Ioc (n / 3) N \ C).card ≤ n) ∨
  (¬ 11 ∣ n ∧ 61 / 140 ≤ s ∧ K * (multiplesInInterval N 11 \ C).card ≤ n) ∨
  (11 ∣ n ∧ s = 37 / 84 ∧ ¬ 13 ∣ n ∧ K * (multiplesInInterval N 13 \ C).card ≤ n)

/-- The two endpoint classifications and the affine order-eleven case. -/
structure FinalClassification (s : ℝ) (q : ℕ) : Prop where
  dvd : 420 ∣ q
  eleven : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, q ∣ n ∧ ¬ 11 ∣ n) →
    s ≤ 61 / 140 → P (61 / 140) = 3 / 28 → FinalElevenCases U S P
  thirteen : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
    P (37 / 84) = 3 / 28 → FinalThirteenCases U S P
  ramp : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, q ∣ n ∧ ¬ 11 ∣ n) →
    61 / 140 < s → P s = (5 * s - 1) / 11 → P (1 / 7) - P (1 / 8) ≠ 1 / 56 →
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s

end Erdos361.Reciprocal
