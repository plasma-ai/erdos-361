module

public import Erdos361.UpperBound.Outer.Bands.CoupledProjection
public import Erdos361.UpperBound.Outer.Bands.ProjectionCounts

/-! # Full-row and terminal-strip caps from two projected ranks -/

@[expose] public section

namespace Erdos361

/-- The actual number of occupied residues satisfies the joint CRT density bound.
Either input projection may come from a higher anchor row. -/
theorem row_card_mul_lcm_le {S : AddSubmonoid ℕ} {x Y Y₀ Y₁ d₀ d j₀ j : ℕ} (hx : 0 < x)
    (hd₀ : 0 < d₀) (hd : 0 < d) (h₀x : d₀ ∣ x) (hdx : d ∣ x)
    (hY₀ : Y ≤ Y₀) (hY₁ : Y ≤ Y₁) (hj₀ : (projectedBandRow S x Y₀ d₀).card ≤ j₀)
    (hj : (projectedBandRow S x Y₁ d).card ≤ j) :
    (rowResidues S x Y).card * Nat.lcm d₀ d ≤
      crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j * x :=
  (row_card_mul_le_projectedBandRow hx (Nat.lcm_pos hd₀ hd) (Nat.lcm_dvd h₀x hdx)).trans
    (Nat.mul_le_mul_right _ (card_jointRowProjection_le hd₀ hd h₀x hdx hY₀ hY₁ hj₀ hj))

/-- The terminal strip pays the joint density times the strip width, with one lattice
rounding site per compatible residue pair. -/
theorem bandRowMass_last_le_jointProjection {S : AddSubmonoid ℕ} {k n x E Y₀ Y₁ d₀ d j₀ j : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hd₀ : 0 < d₀) (hd : 0 < d) (h₀x : d₀ ∣ x) (hdx : d ∣ x)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hj₀ : (projectedBandRow S x Y₀ d₀).card ≤ j₀)
    (hj : (projectedBandRow S x Y₁ d).card ≤ j) :
    let a := (x : ℝ) / n
    let M := ⌊bandJoin k / a⌋₊
    let C := crtPairCap (d₀ / Nat.gcd d₀ d) (d / Nat.gcd d₀ d) j₀ j
    E - (M - 1) * x ≤ Y₀ → E - (M - 1) * x ≤ Y₁ →
      bandRowMass S n x E (M - 1) ≤
        (bandJoin k - M * a) * ((C : ℝ) / Nat.lcm d₀ d) + (C : ℝ) / n := by
  intro a M C hY₀ hY₁
  exact bandRowMass_last_le_projection hn hx hxS hmin (Nat.lcm_pos hd₀ hd)
    (Nat.lcm_dvd h₀x hdx) hE (card_jointRowProjection_le hd₀ hd h₀x hdx hY₀ hY₁ hj₀ hj)

end Erdos361
