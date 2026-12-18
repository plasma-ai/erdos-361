module

public import Erdos361.Exact.TenSideHighData

/-! # The nontrivial residue classes of the shortest prefix -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Step d, parameter one and consecutive compatible arities h and
h + d bracketing the target. -/
structure TenSideHighResidue (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a : ℝ) (d h : ℕ) where
  ha : a ≤ 4 / 55
  hp : a / 12 ≤ P (43 / 220 - 3 * a / 2)
  w : ℝ
  hw : w ≤ 43 / 220 - 3 * a / 2 - a
  hlo : d * P (43 / 220 - 3 * a / 2) ≤ w
  hhi : w ≤ 2 * d * P (43 / 220 - 3 * a / 2)
  hu : h * a + (h - 2 : ℝ) * w + 2 * d * P (43 / 220 - 3 * a / 2) ≤ 1
  hl : 1 ≤ ((h : ℝ) + d) * a + 2 * w - 2 * d * P (43 / 220 - 3 * a / 2)
  ρ : ZMod d
  hρ : ρ ≠ 0
  hfill : ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ,
    k * a + 2 * w - 2 * d * P (43 / 220 - 3 * a / 2) < lo →
    hi < k * a + (k - 2 : ℝ) * w + 2 * d * P (43 / 220 - 3 * a / 2) →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ → lo * n ≤ z →
      (z : ℝ) ≤ hi * n → z ∈ S n

end Erdos361.Reciprocal
