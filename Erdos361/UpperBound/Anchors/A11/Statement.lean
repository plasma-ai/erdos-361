module

public import Erdos361.Certificates.Row0Missing13.Cover
import Mathlib.Tactic.Ring

/-! # Anchor A11: four full summands in a bounded cyclic quotient

A projected word with four intact full copies of the prefix lives in a quotient `ZMod e` whose
fourfold omits the normalized target and is aperiodic. For `e ≤ 63` the width rows of that
quotient bound the prefix mass, so a strict excess forces `64 ≤ e`. The cutoff, the
least-element scale, the class and the mass bound are parameters: row 0 uses `7/30`, `1/250`,
`60060` and `1/30`, and row 25 uses its moving cutoff, `1/40`, `4620` and `(3s - 1/4)/13`.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.A11

/-- The width rows of a bounded quotient at cutoff `s` and least-element scale `a`. The mass
`w r` of a label is in units of `n/e`. -/
structure FourFullWidths {G : Type} [AddCommGroup G] [DecidableEq G]
    (s : ℝ) (A : Finset G) (b : G) (a : ℝ) (w : G → ℝ) : Prop where
  /-- Widths are nonnegative. -/
  nonneg : ∀ r, 0 ≤ w r
  /-- An unoccupied label has zero width. -/
  offSupport : ∀ r, r ∉ A → w r = 0
  /-- Site counting above the least positive element. -/
  site : ∀ r ∈ A, w r ≤ s - a
  /-- Translation by a first representative. -/
  translation : ∀ x ∈ A, ∀ y ∈ A, w x + w y - w (x + y) ≤ s
  /-- Either the initial pair is light, or the target word obeys the tail bound. -/
  disjunction : ∀ x ∈ A, ∀ y ∈ A, ∀ rest : List G, (∀ r ∈ rest, r ∈ A) →
    x + y + rest.sum = b → w x + w y ≤ s + a ∨
      w x + w y + (rest.map w).sum ≤ (rest.length + 2 : ℕ) * s - 1

/-- **A11, finite form.** In every normalized quotient of order at most `63` on the class `d`,
an aperiodic fourfold omitting the target and the width rows at cutoff `s` and scale at least
`a₀` bound the prefix mass by `e * B`. -/
def FourFullWidthBound (d : ℕ) (s a₀ B : ℝ) : Prop :=
  ∀ {e b : ℕ} [NeZero e] {A : Finset (ZMod e)} {a : ℝ} {w : ZMod e → ℝ},
    e ≤ 63 → 0 < b → b < e → b ∣ e → Nat.gcd e d ∣ b → (0 : ZMod e) ∈ A →
    (b : ZMod e) ∉ (A + A) + (A + A) → Aperiodic ((A + A) + (A + A)) →
    a₀ ≤ a → FourFullWidths s A (b : ZMod e) a w → ∑ z ∈ A, w z ≤ e * B

/-- **A11 for row 0.** At cutoff `7/30` on multiples of `60060`, from scale `1/250` on, the
bounded quotients carry mass at most `1/30`. -/
theorem fourFullWidthBound_row0 : FourFullWidthBound 60060 (7 / 30) (1 / 250) (1 / 30) := by
  intro e b _ A a w he hb hbe hdvd hgcd h0 hmiss haper ha hw
  have h := Certificates.Row0Missing13.missing13_width_bound he hb hbe hdvd hgcd h0 hmiss haper
    ha ⟨hw.nonneg, hw.offSupport, hw.site, hw.translation, hw.disjunction⟩
  exact h.trans_eq (by ring)

end Erdos361.A11
