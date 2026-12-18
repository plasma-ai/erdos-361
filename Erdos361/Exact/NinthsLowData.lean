module

public import Erdos361.Exact.NinthsData
public import Erdos361.UpperBound.Rows.T3.PrefixLev

/-! # Lev data for the prefix through four ninths minus three minima -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The limiting span, step and filled intervals of the prefix used at four ninths. -/
structure NinthsLev (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a b : ℝ) (d j : ℕ) (ρ : ZMod d) (y : ℕ → ℕ) : Prop where
  hd : 1 ≤ d
  hj : 1 ≤ j
  hab : a ≤ b
  hbc : b ≤ 4 / 9 - 3 * a
  hPb : P b = P (4 / 9 - 3 * a)
  hwLo : d * j * P (4 / 9 - 3 * a) ≤ b - a
  hwHi : b - a ≤ d * (j + 1) * P (4 / 9 - 3 * a)
  hbLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)
  hwLim : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a))
  hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(4 / 9 - 3 * a) * n⌋₊ ∧
    (leastPositive (S n) : ZMod d) = ρ ∧
    differenceStep (prefixMembers (S n) ⌊(4 / 9 - 3 * a) * n⌋₊) (leastPositive (S n)) = d ∧
    leastPositive (S n) ∈ prefixMembers (S n) ⌊(4 / 9 - 3 * a) * n⌋₊ ∧
    prefixMembers (S n) ⌊(4 / 9 - 3 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)
  hfill : ∀ k : ℕ, 2 * j ≤ k → ∀ lo hi : ℝ,
    (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (4 / 9 - 3 * a) < lo →
    hi < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (4 / 9 - 3 * a) →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n

end Erdos361.Reciprocal
