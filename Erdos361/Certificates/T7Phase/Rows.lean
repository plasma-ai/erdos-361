module

public import Erdos361.Certificates.Cert8A.Affine
public import Erdos361.Certificates.T7Phase.Checker
public import Erdos361.UpperBound.Rows.T7.LevPrefix

/-! # The rows of the phase cells

At the least scale `a` the edges of a group are
`E i = b + m a`, from `s = 23/60` down to `E K = a`, and the bins are `(E (r + 1), E r]`. A window
`(i, i')` of the period `k a` holds the bins from `i` to `i'`, with `E i' = E i - k a`, or
`E i' = a` above `E i - k a`; its mass is `Z_{k a}(E i)`.

`Row.Holds` states each row for the profile `P` under the gates that the checker tests at both
ends of the scale interval:

* `half`: below the case floor `L` of the density `ρ = 3/8` or `5/18`, the bins from `i` to `i'`
  carry at most `ρ (E i - E i')`;
* `dword`: a word of least windows with tops summing to at most `1 + a`, three or four of them
  at least the case ceiling `D`, carries at most `a`;
* `pair`: the pair cap at the least scale, `Z_a(u) + Z_a(v) ≤ a/2 + (u + v - (1 + a)/2)₊`;
* `pairY`: the same cap at the period `k x`, with `k a` in place of `a`;
* `growth` and `reflect`: bounds on the `h`-fold sums shifted by `p x`;
* `pure` and `g31`: the pure and repeated-slot triples at the period `k x`;
* `dcap`: the donor mass `P(E i) ≤ π(a)` below the cutoff `E i` of the donor;
* `lev`: the Lev prefix `P(E i) ≤ P_Lev(E i)` at the ceilings `7/20`, `7/20`, `2/15`.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Phase

open Cert8A (Aff)

/-- The edge `i` at the scale `a`. -/
noncomputable def Group.edgeAt (g : Group) (a : ℝ) (i : ℕ) : ℝ := (g.edge i).real a

/-- The density of a half row. -/
noncomputable def rhoReal (four : Bool) : ℝ := if four then 5 / 18 else 3 / 8

/-- A row of cell `c` of group `g` holds for the profile `P` at the scale `a`. -/
def Row.Holds (g : Group) (c : Cell) (P : ℝ → ℝ) (a : ℝ) : Row → Prop
  | .half four i i' => ∀ L, (c.case four).1 = some L → g.edgeAt a i ≤ L.real a →
      P (g.edgeAt a i) - P (g.edgeAt a i') ≤ rhoReal four * (g.edgeAt a i - g.edgeAt a i')
  | .dword four slots => ∀ Dc, (c.case four).2 = some Dc →
      (slots.map fun w => g.edgeAt a w.1).sum ≤ 1 + a →
      denseSlots four ≤ (slots.filter fun w => decide (Dc.real a ≤ g.edgeAt a w.1)).length →
      (slots.map fun w => windowMass P a (g.edgeAt a w.1)).sum ≤ a
  | .pair w v => windowMass P a (g.edgeAt a w.1) + windowMass P a (g.edgeAt a v.1) ≤
      a / 2 + max 0 (g.edgeAt a w.1 + g.edgeAt a v.1 - (1 + a) / 2)
  | .pairY k w v =>
      windowMass P (k * a) (g.edgeAt a w.1) + windowMass P (k * a) (g.edgeAt a v.1) ≤
        k * a / 2 + max 0 (g.edgeAt a w.1 + g.edgeAt a v.1 - (1 + k * a) / 2)
  | .growth i j h p gg l =>
      h * (P (g.edgeAt a i) - P (g.edgeAt a j)) - (P (g.edgeAt a gg) - P (g.edgeAt a l)) ≤
        max 0 (h * g.edgeAt a i + p * a - g.edgeAt a gg) +
          max 0 (g.edgeAt a l - (h * g.edgeAt a j + p * a))
  | .reflect i j h p gg l =>
      h * (P (g.edgeAt a i) - P (g.edgeAt a j)) + (P (g.edgeAt a gg) - P (g.edgeAt a l)) ≤
        h * (g.edgeAt a i - g.edgeAt a j) + max 0 (1 - (h * g.edgeAt a i + p * a) - g.edgeAt a l) +
          max 0 (g.edgeAt a gg - 1 + (h * g.edgeAt a j + p * a))
  | .pure k w => k * a ≤ g.edgeAt a w.1 → 3 * g.edgeAt a w.1 ≤ 1 + k * a →
      k * a ≤ 6 * (1 - 4 * g.edgeAt a w.1 + 3 * (k * a)) →
      windowMass P (k * a) (g.edgeAt a w.1) ≤ k * a / 3
  | .g31 k j w v tail => (j = 1 ∨ j = 2) → g.edgeAt a w.1 ≤ 1 →
      j * g.edgeAt a w.1 + (3 - j : ℕ) * g.edgeAt a v.1 ≤ 1 + k * a →
      (j = 2 → 2 * g.edgeAt a v.1 ≤ 1 + k * a) →
      j * windowMass P (k * a) (g.edgeAt a w.1) +
          (3 - j : ℕ) * windowMass P (k * a) (g.edgeAt a v.1) ≤
        k * a + max 0 ((1 - 2 * j) * (k * a) +
          j * (if tail then g.edgeAt a w.1 - a else k * a) +
          j * (g.edgeAt a w.1 - (1 - j * g.edgeAt a w.1 - (3 - j : ℕ) * g.edgeAt a v.1 +
            2 * (k * a)))) / (8 * (j + 1))
  | .dcap i => ∀ π, c.donor = some π → P (g.edgeAt a i) ≤ π.real a
  | .lev i => P (g.edgeAt a i) ≤ T7.levPrefix (7 / 20) (7 / 20) (2 / 15) (g.edgeAt a i)

end Erdos361.Certificates.T7Phase
