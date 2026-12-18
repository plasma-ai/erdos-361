module

public import Erdos361.Exact.EighthJoinData
public import Erdos361.UpperBound.General.ShortDonor

/-! # The remaining short prefix types at the switch at 23/60 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A step-one Lev block from the prefix two periods below the cutoff. -/
structure EighthJoinSmallDonor (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) (j : ℕ) where
  b : ℝ
  y : ℕ → ℕ
  hb : b ≤ 23 / 60 - 2 * a
  hp : 1 / 12 - 2 * a / 3 ≤ P (23 / 60 - 2 * a)
  he : P b = P (23 / 60 - 2 * a)
  hw : j * P (23 / 60 - 2 * a) ≤ b - a
  hw' : b - a ≤ (j + 1) * P (23 / 60 - 2 * a)
  hlim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)
  hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a))
  hev : ∀ᶠ n in U,
    y n ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
    differenceStep (prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
    leastPositive (S n) ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
    prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)
  hfill : ∀ k : ℕ, 2 * j ≤ k → ∀ lo hi : ℝ,
    k * a + 2 * j * (b - a) - j * (j + 1) * P (23 / 60 - 2 * a) < lo →
    hi < k * a + (k - 2 * j) * (b - a) + j * (j + 1) * P (23 / 60 - 2 * a) →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n

end Erdos361.Reciprocal
