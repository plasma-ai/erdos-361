module

public import Erdos361.Certificates.Dense.Supports

/-!
# Dense-prefix certificate for the order-seven row

The support misses the normalized target in two slots. Word costs and the largest
missing zero-class multiple bound the prefix mass, with one order-14 contraction.
-/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

/-- The normalized conductor cap from the strip prefix at `1/20`. -/
noncomputable def ceiling (d : ℕ) : ℝ := 1679 / (1600 * (d : ℝ)) - 1 / 20 + (d : ℝ) / 1679

/-- The exceptional order-14 support, with label 7 retained for contraction. -/
def Exceptional (d b : ℕ) (E : Finset ℕ) : Prop := d = 14 ∧ b = 2 ∧ E = {3, 5, 7, 10, 12}

/-- The certificate bounds the support correction, keeping the exceptional class-7 cost. -/
def Cap (d b : ℕ) (E : Finset ℕ) : Prop :=
  ∀ {s z : ℝ}, 13 / 36 ≤ s → s ≤ 2 / 5 → 0 ≤ z → z ≤ ceiling d →
    ∀ {w : ℕ → ℝ}, (∀ r ∈ E, 0 ≤ w r) →
      (∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b → 1 - z ≤ (word.map w).sum) →
      ((E.card : ℝ) + 1) * s - z / 2 - ∑ r ∈ E, w r ≤ (d : ℝ) * ((3 * s - 1 / 2) / 7) ∨
      Exceptional d b E ∧
        ((E.card : ℝ) + 1) * s - z / 2 - ∑ r ∈ E, w r ≤ 6 * s - 1 + z / 2 - w 7

end Erdos361.Certificates.Row17Dense
