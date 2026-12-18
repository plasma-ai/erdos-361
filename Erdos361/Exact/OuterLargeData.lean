module

public import Erdos361.Exact.OuterProfileData

/-! # The limiting Lev interval on the outer bands -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The loss at each end of the sum interval. -/
noncomputable def outerLargeLoss (d κ : ℕ) (a b m : ℝ) : ℝ :=
  (κ : ℝ) * (2 * (b - a) - ((κ : ℝ) + 1) * (d * m))

/-- Equality in the gap bounds gives an active interval, a plateau,
or the odd progression at their common endpoint. -/
def OuterLargeCases (k d j : ℕ) (a b m s : ℝ) : Prop :=
  (d = 1 ∧ bandJoin k ≤ s ∧ m = s - 1 / ((k : ℝ) + 1) ∧ a = 1 / ((k : ℝ) + 1)) ∨
  (d = 1 ∧ s ≤ bandJoin k ∧ m = bandBaseline k ∧ a = 1 / ((k : ℝ) + 2) ∧
    b = 1 / ((k : ℝ) + 1)) ∨
  (d = 2 ∧ j = k + 2 ∧ s = bandJoin k ∧ m = bandBaseline k ∧ a = 1 / ((k : ℝ) + 2))

/-- The difference step, Lev parameter, first compatible arity, and top
of the prefix. Omitting the target constrains both the chosen arity
and every full interval wider than the least member. -/
structure OuterLargeGeometry (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) (k d κ j : ℕ) (b : ℝ) : Prop where
  hd : 1 ≤ d
  hκ : 1 ≤ κ
  hb : b ≤ s
  hlo : (κ : ℝ) * (d * P s) ≤ b - a
  hhi : b - a ≤ ((κ : ℝ) + 1) * (d * P s)
  hj : 2 < (j : ℝ) * (a + b + d * P s)
  hprev : k + d < j → ((j : ℝ) - d) * (a + b + d * P s) ≤ 2
  hy : ∃ y : ℕ → ℕ, Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
    ∀ᶠ n in U, ∀ x ∈ prefixMembers (S n) ⌊s * n⌋₊, x ≤ y n
  hodd : d = 2 → 2 ∣ j ∧ ∀ᶠ n in U, ∀ x ∈ prefixMembers (S n) ⌊s * n⌋₊, Odd x
  hgap : 2 * κ ≤ j →
    1 ≤ (j : ℝ) * a + outerLargeLoss d κ a b (P s) ∨
    (j : ℝ) * b - outerLargeLoss d κ a b (P s) ≤ 1
  hreserve : d = 1 → ∀ H : ℕ, 2 * κ ≤ H →
    (H : ℝ) * a + outerLargeLoss d κ a b (P s) < 1 →
    (H : ℝ) * (b - a) - 2 * outerLargeLoss d κ a b (P s) ≤ a

end Erdos361.Reciprocal
