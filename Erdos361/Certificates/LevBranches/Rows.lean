module

public import Erdos361.Certificates.LevBranches.Eliminate
public import Mathlib.Data.Fin.VecNotation

/-!
# The translated Lev alternatives on a region

A region of cutoffs `s` and minimum scales `a`, a rectangle `[s0, s1] × [a0, a1]` cut by extra
rows, carries the score `rate * a + p`, where `p` is the physical mass of a shortened donor
through the affine cutoff `t(s, a)` and `b` is the limiting top of that donor.
`Box.Alternative` is the disjunction that the translated Lev theorem
leaves: no mass, a wide donor, a packing bound at a difference step `d` that does not divide the
class, or, at a step that divides it, the packing bounds with Lev's interval `[L_h, U_h]` of
arity `h` reaching `1` at the first compatible arity or crossing `1` between two successive
compatible arities. Here `k` is Lev's parameter and
`L_h = (h - 2k) a + 2k b - k (k + 1) d p`, `U_h = 2k a + (h - 2k) b + k (k + 1) d p`. The
compatible arities are all `h ≥ 2k` when the donor contains twice its least element, and the
multiples of `d` otherwise.
-/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- A region with its score, its benchmark, its donor cutoff and the class of the target. -/
structure Box where
  /-- Least cutoff. -/
  s0 : NQ
  /-- Greatest cutoff. -/
  s1 : NQ
  /-- Least minimum scale. -/
  a0 : NQ
  /-- Greatest minimum scale. -/
  a1 : NQ
  /-- Extra rows in `(s, a)` that cut the rectangle to a polygon. -/
  clip : List (Row 4)
  /-- The rate of the score `rate * a + p`. -/
  rate : SQ
  /-- The slope of the benchmark `slope * s + intercept`. -/
  slope : SQ
  /-- The intercept of the benchmark. -/
  intercept : SQ
  /-- The constant of the donor cutoff `top0 + topS * s + topA * a`. -/
  top0 : SQ
  /-- The coefficient of `s` in the donor cutoff. -/
  topS : SQ
  /-- The coefficient of `a` in the donor cutoff. -/
  topA : SQ
  /-- The targets are multiples of `divisor`. -/
  divisor : ℕ
  /-- The last arity tested; soundness needs `(hmax + 1) a0 ≥ 1`. -/
  hmax : ℕ
  /-- Whether the compatible arities step by `d` rather than by `1`. -/
  stepped : Bool
  /-- Whether the step `d = 8` with `k = 1` is excluded beforehand. -/
  dropEight : Bool

/-- The donor cutoff `t(s, a)`. -/
def Box.top (B : Box) (s a : ℝ) : ℝ :=
  (B.top0.val : ℝ) + B.topS.val * s + B.topA.val * a

/-- The step between compatible arities at difference step `d`. -/
def Box.stride (B : Box) (d : ℕ) : ℕ :=
  if B.stepped then d else 1

/-- The first compatible arity at difference step `d` and Lev parameter `k`: the least multiple
of the stride that is at least `2k`. -/
def Box.first (B : Box) (d k : ℕ) : ℕ :=
  (2 * k + B.stride d - 1) / B.stride d * B.stride d

/-- Lev's lower endpoint `L_h`. -/
noncomputable def levL (d k h : ℕ) (b a p : ℝ) : ℝ :=
  ((h : ℝ) - 2 * k) * a + 2 * k * b - k * (k + 1) * d * p

/-- Lev's upper endpoint `U_h`. -/
noncomputable def levU (d k h : ℕ) (b a p : ℝ) : ℝ :=
  2 * k * a + ((h : ℝ) - 2 * k) * b + k * (k + 1) * d * p

/-- The translated Lev alternatives for the cutoff `s`, donor top `b`, minimum scale `a` and
donor mass `p`. -/
def Box.Alternative (B : Box) (s b a p : ℝ) : Prop :=
  p ≤ 0 ∨ a + 16 * p ≤ B.top s a ∨
    ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 15 ∧ 1 ≤ k ∧ k * d ≤ 15 ∧ ¬(B.dropEight = true ∧ d = 8 ∧ k = 1) ∧
      ((B.divisor % d ≠ 0 ∧ a + k * d * p ≤ B.top s a) ∨
        (B.divisor % d = 0 ∧ b ≤ B.top s a ∧ a + k * d * p ≤ b ∧ b ≤ a + (k + 1) * d * p ∧
          (1 ≤ levL d k (B.first d k) b a p ∨
            ∃ h : ℕ, B.first d k ≤ h ∧ h ≤ B.hmax ∧ B.stride d ∣ h ∧
              levU d k h b a p ≤ 1 ∧ 1 ≤ levL d k (h + B.stride d) b a p)))

/-- The row `cs * s + cb * b + ca * a + cp * p ≤ rhs` in the coordinates `(s, b, a, p)`. -/
def row (cs cb ca cp rhs : SQ) (strict : Bool := false) : Row 4 :=
  ⟨![cs, cb, ca, cp], rhs, strict⟩

/-- The natural number `n` as a coefficient. -/
def nat (n : ℕ) : SQ := SQ.ofNat n

/-- The negative of the natural number `n` as a coefficient. -/
def neg (n : ℕ) : SQ := SQ.negate (SQ.ofNat n)

/-- The excess `rate * a + p > slope * s + intercept`, the rectangle, `p ≥ 0` and the clip. -/
def Box.base (B : Box) : List (Row 4) :=
  [row B.slope (nat 0) (SQ.negate B.rate) (neg 1) (SQ.negate B.intercept) true,
    row (nat 0) (nat 0) (neg 1) (nat 0) (SQ.negate (SQ.ofNQ B.a0)),
    row (nat 0) (nat 0) (nat 1) (nat 0) (SQ.ofNQ B.a1),
    row (neg 1) (nat 0) (nat 0) (nat 0) (SQ.negate (SQ.ofNQ B.s0)),
    row (nat 1) (nat 0) (nat 0) (nat 0) (SQ.ofNQ B.s1),
    row (nat 0) (nat 0) (nat 0) (neg 1) (nat 0)] ++ B.clip

/-- No mass: `p ≤ 0`. -/
def zeroRow : Row 4 := row (nat 0) (nat 0) (nat 0) (nat 1) (nat 0)

/-- A wide donor: `a + m p ≤ t(s, a)`. -/
def Box.wideRow (B : Box) (m : ℕ) : Row 4 :=
  row (SQ.negate B.topS) (nat 0) (SQ.sub (nat 1) B.topA) (nat m) B.top0

/-- Packing: `b ≤ t(s, a)` and `a + k d p ≤ b ≤ a + (k + 1) d p`. -/
def Box.packRows (B : Box) (d k : ℕ) : List (Row 4) :=
  [row (SQ.negate B.topS) (nat 1) (SQ.negate B.topA) (nat 0) B.top0,
    row (nat 0) (neg 1) (nat 1) (nat (k * d)) (nat 0),
    row (nat 0) (nat 1) (neg 1) (neg ((k + 1) * d)) (nat 0)]

/-- `L_h ≥ 1`. -/
def levLower (d k h : ℕ) : Row 4 :=
  row (nat 0) (neg (2 * k)) (neg (h - 2 * k)) (nat (k * (k + 1) * d)) (neg 1)

/-- `U_h ≤ 1`. -/
def levUpper (d k h : ℕ) : Row 4 :=
  row (nat 0) (nat (h - 2 * k)) (nat (2 * k)) (nat (k * (k + 1) * d)) (nat 1)

end Erdos361.Certificates.LevBranches
