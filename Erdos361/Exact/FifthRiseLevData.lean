module

public import Erdos361.Exact.FifthRiseData
public import Erdos361.UpperBound.Rows.T3.PrefixLev

/-! # Translated Lev intervals on the rise to two fifths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A positive prefix of span less than seven times its mass. Its filled
intervals avoid the target on compatible lattices and both reflections
through the full interval on every lattice. -/
structure FifthRiseLev (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a r t b : ℝ) (d j : ℕ) : Prop where
  hd : 1 ≤ d
  hj : 1 ≤ j
  hdj : d * j ≤ 6
  hab : a ≤ b
  hbt : b ≤ t
  hPb : P b = P t
  hpack : d * j * P t ≤ b - a
  hwidth : b - a ≤ d * (j + 1) * P t
  hblock : ∃ (ρ : ZMod d) (y : ℕ → ℕ),
    Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
    Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)) ∧
    (∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧ (leastPositive (S n) : ZMod d) = ρ ∧
      differenceStep (prefixMembers (S n) ⌊t * n⌋₊) (leastPositive (S n)) = d ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) ∧
    ∀ h : ℕ, 2 * j ≤ h → ∀ lo hi : ℝ,
      (h : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P t < lo →
      hi < (h : ℝ) * a + (h - 2 * j) * (b - a) + j * (j + 1) * d * P t →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n
  hexcl : ∀ h : ℕ, 2 * j ≤ h →
    let L := (h : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P t
    let R := (h : ℝ) * a + (h - 2 * j) * (b - a) + j * (j + 1) * d * P t
    (d ∣ h → 1 ≤ L ∨ R ≤ 1) ∧
    (1 - r ≤ L ∨ R ≤ 1 - r) ∧ (1 - 2 * r ≤ L ∨ R ≤ 1 - 2 * r)

end Erdos361.Reciprocal
