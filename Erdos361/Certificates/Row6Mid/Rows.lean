module

public import Erdos361.Certificates.Row6Mid.Checker
public import Erdos361.Certificates.T7Phase.Rows

/-! # The rows of the row 6 mid-range cells

At the least scale `a` the edges of a group are `E i = b + m a`, from `s = 37/84` down to
`E K = a`, and the bins are `(E (r + 1), E r]`. A window `(i, i')` of the period `k a` holds the
bins from `i` to `i'`; its mass is `Z_{k a}(E i)`.

`Row.Holds` states each row for the profile `P` under the gates that the checker tests at both
ends of the scale interval:

* `pair`: the pair cap at the least scale, `Z_a(u) + Z_a(v) ≤ a/2 + (u + v - (1 + a)/2)₊`;
* `growth` and `reflect`: growth and reflection bounds for the `h`-fold sums shifted by `p x`;
* `pure` and `g31`: the pure and repeated-slot triples at the period `k x`;
* `triple`: in the branch of the triples of index `q`, three least windows with tops summing to
  at most `σ_q = 3s - q a` carry at most `a`;
* `dens`: in the branch of the density of index `q`, below the purity height
  `H_q = 1 - 3s + (q + 2) a`, and when `σ_q ≤ 1 + a`, the bins from `i` to `i'` carry at most
  `(E i - E i') / 8`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row6Mid

open T7Phase (Group)

/-- A row of cell `c` of group `g` holds for the profile `P` at the scale `a`. -/
def Row.HoldsAt (s : ℝ) (g : Group) (c : Cell) (P : ℝ → ℝ) (a : ℝ) : Row → Prop
  | .pair w v => windowMass P a (g.edgeAt a w.1) + windowMass P a (g.edgeAt a v.1) ≤
      a / 2 + max 0 (g.edgeAt a w.1 + g.edgeAt a v.1 - (1 + a) / 2)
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
  | .triple u v w => ∀ q, c.tq = some q → a ≤ g.edgeAt a u.1 → a ≤ g.edgeAt a v.1 →
      a ≤ g.edgeAt a w.1 →
      g.edgeAt a u.1 + g.edgeAt a v.1 + g.edgeAt a w.1 ≤ 3 * s - q * a →
      windowMass P a (g.edgeAt a u.1) + windowMass P a (g.edgeAt a v.1) +
        windowMass P a (g.edgeAt a w.1) ≤ a
  | .dens i i' => ∀ q, c.dq = some q → a ≤ g.edgeAt a i' → g.edgeAt a i' ≤ g.edgeAt a i →
      g.edgeAt a i ≤ 1 - 3 * s + (q + 2) * a → 3 * s - q * a ≤ 1 + a →
      P (g.edgeAt a i) - P (g.edgeAt a i') ≤ (g.edgeAt a i - g.edgeAt a i') / 8

abbrev Row.Holds (g : Group) (c : Cell) (P : ℝ → ℝ) (a : ℝ) (r : Row) : Prop :=
  r.HoldsAt (cutoff.val : ℝ) g c P a

end Erdos361.Certificates.Row6Mid
