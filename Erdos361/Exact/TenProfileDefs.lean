module

public import Erdos361.UpperBound.Shared.Basic

/-!
# Window and lattice bounds for the three bands at 3/10

The projections include a copy of the top window. A dense interval
in that window forces every bounded quotient of the projected sum to
be full. The same interval excludes 7/10 from any open Lev block.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def TenProjection (P : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ t : List ℝ, (∀ z ∈ t, 0 ≤ z ∧ z ≤ 3 / 10) → 3 / 10 + t.sum ≤ 1 + a →
    P (3 / 10) - P (3 / 10 - a) + (t.map (fun z => P z - P (z - a))).sum ≤ a

/-- The predicate on the span retains the location of the final occupied site. -/
def TenLev (a t p : ℝ) (F : ℝ → Prop) : Prop :=
  ∃ (d j : ℕ) (w : ℝ), F w ∧ 1 ≤ d ∧ 1 ≤ j ∧ w ≤ t - a ∧
    d * j * p ≤ w ∧ w ≤ d * (j + 1) * p ∧
    ∀ h : ℕ, 2 * j ≤ h →
      let L := h * a + 2 * j * w - j * (j + 1) * d * p
      let R := h * a + (h - 2 * (j : ℝ)) * w + j * (j + 1) * d * p
      (d ∣ h → d ∣ 420 → L < 1 → R ≤ 1) ∧
      (L < 7 / 10 → R ≤ 7 / 10)

end Erdos361.Reciprocal
