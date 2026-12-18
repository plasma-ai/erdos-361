module

public import Erdos361.Exact.OuterTableRows

/-! # Limiting data for the stability comparison below one sixth -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Classification of competitive monoid prefixes at a fixed cutoff. -/
def OuterClassification (k : ℕ) (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    OuterProfileData U S P a s k → OuterProfileShape U S P s k

/-- The lower bounds supplied by the available rows in either column. -/
structure OuterStableRates (U : Ultrafilter ℕ) (k : ℕ) (s m : ℝ) : Prop where
  hm : bandBase k s ≤ m
  hmul : ∀ q : ℕ, k + 2 ≤ q → q ≤ k + 3 →
    (∀ᶠ n : ℕ in U, ¬ q ∣ n) → s / q ≤ m
  hprime : ∀ p : ℕ, p.Prime → k + 2 ≤ p → p ≤ outerPrimeLimit k →
    (∀ᶠ n : ℕ in U, ¬ p ∣ n) → (2 * s - 1 / ((p : ℝ) - 1)) / p ≤ m

/-- The retained core and the original set have full limiting mass
in the competing profile. -/
structure OuterStableData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) (k : ℕ) (N : ℕ → ℕ) (A B : ℕ → Finset ℕ) : Prop where
  D : OuterProfileData U S P a s k
  hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s)
  hf : Tendsto (fun n => ((A n).card : ℝ) / n) U (𝓝 (P s))
  hA : ∀ᶠ n in U, A n ⊆ Icc 1 (N n)
  hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n
  hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0)

end Erdos361.Reciprocal
