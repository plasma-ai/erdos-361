module

public import Erdos361.Certificates.Cert8A.Checker

/-! # Checker for the donor split of the phase cells

A domain is a closed interval `[lo, hi]` of least scales `a` with an affine donor cutoff `c(a)`
and an affine cap `π(a) > 0`. The bottom donor `S ∩ [x_n, c n]` has mass `p`.
In case B, `p > π(a)`, its difference step `d`, Lev
parameter `k` and span `w` satisfy `d k p ≤ w ≤ d (k + 1) p` and `w ≤ c(a) - a`, and every
`h ≥ 2k` divisible by `d` gives a block from `A_h n` to `Z_h n` in the class of `n`, where
`A_h = h a + 2 k w - k (k + 1) d p` and `Z_h = h a + (h - 2k) w + k (k + 1) d p`.

A domain passes when `M π ≥ c - a` at both ends, so every type has `d k < M`, and every type
with `d k < M` has `d ∣ 420` and a tree that passes. A tree cuts the polytope of `(a, p, w)` by
affine forms. Each leaf combines the constraints in force (the cuts of its path, latest first,
then the six constraints of the type) with nonnegative multipliers, and shows either that its
piece is empty or that one block `h` has `1 - A_h > 0` and `Z_h - 1 > 0` on it: the target minus
the combination is a positive constant. -/

@[expose] public section

namespace Erdos361.Certificates.T7Donors

open Cert8A (Aff)

/-- An affine form `c₀ + c_a a + c_p p + c_w w` in the scale, the donor mass and the span. -/
structure Lin where
  /-- The constant term. -/
  c₀ : SQ
  /-- The coefficient of the scale. -/
  ca : SQ
  /-- The coefficient of the donor mass. -/
  cp : SQ
  /-- The coefficient of the span. -/
  cw : SQ

/-- The zero form. -/
def Lin.zero : Lin := ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat 0⟩

/-- The negated form. -/
def Lin.negate (f : Lin) : Lin := ⟨SQ.negate f.c₀, SQ.negate f.ca, SQ.negate f.cp, SQ.negate f.cw⟩

/-- The cut `m - x ≥ 0` on the scale (`i = 0`), the donor mass (`i = 1`) or the span (`i = 2`). -/
def Lin.cut (i : ℕ) (m : NQ) : Lin :=
  ⟨SQ.ofNQ m, cond (Nat.beq i 0) (SQ.negate (SQ.ofNat 1)) (SQ.ofNat 0),
    cond (Nat.beq i 1) (SQ.negate (SQ.ofNat 1)) (SQ.ofNat 0),
    cond (Nat.beq i 2) (SQ.negate (SQ.ofNat 1)) (SQ.ofNat 0)⟩

/-- `f - λ g`. -/
def Lin.subSmul (f : Lin) (lam : NQ) (g : Lin) : Lin :=
  ⟨SQ.sub f.c₀ (SQ.mul (SQ.ofNQ lam) g.c₀), SQ.sub f.ca (SQ.mul (SQ.ofNQ lam) g.ca),
    SQ.sub f.cp (SQ.mul (SQ.ofNQ lam) g.cp), SQ.sub f.cw (SQ.mul (SQ.ofNQ lam) g.cw)⟩

/-- `f` minus the combination of the constraints `cs` with the multipliers `lam`. -/
def residual (cs : List Lin) : Lin → List (ℕ × NQ) → Lin
  | f, [] => f
  | f, (i, lam) :: rest => residual cs (f.subSmul lam (cs.getD i Lin.zero)) rest

/-- The value is zero. -/
def isZero (q : SQ) : Bool := SQ.le q (SQ.ofNat 0) && SQ.le (SQ.ofNat 0) q

/-- The form is a positive constant. -/
def Lin.posConst : Lin → Bool
  | ⟨c₀, ca, cp, cw⟩ => isZero ca && isZero cp && isZero cw && SQ.lt (SQ.ofNat 0) c₀

/-- The combination of the constraints leaves a positive constant of `f`. -/
def positive (cs : List Lin) (lam : List (ℕ × NQ)) (f : Lin) : Bool :=
  (residual cs f lam).posConst

/-- The left end of the block: `1 - A_h = 1 - h a - 2 k w + k (k + 1) d p`. -/
def targetA (d k h : ℕ) : Lin :=
  ⟨SQ.ofNat 1, SQ.negate (SQ.ofNat h), SQ.ofNat (k * (k + 1) * d), SQ.negate (SQ.ofNat (2 * k))⟩

/-- The right end of the block: `Z_h - 1 = h a + (h - 2k) w + k (k + 1) d p - 1`. -/
def targetZ (d k h : ℕ) : Lin :=
  ⟨SQ.negate (SQ.ofNat 1), SQ.ofNat h, SQ.ofNat (k * (k + 1) * d), SQ.ofNat (h - 2 * k)⟩

/-- A tree of cuts with a certificate at each leaf. -/
inductive Tree where
  /-- The piece is empty. -/
  | empty (lam : List (ℕ × NQ))
  /-- The block `h` straddles the target on the piece. -/
  | hit (h : ℕ) (lamA lamZ : List (ℕ × NQ))
  /-- The cut `s ≥ 0` on the left and `s ≤ 0` on the right. -/
  | split (s : Lin) (l r : Tree)

/-- A tree passes for the type `(d, k)` under the constraints `cs`. -/
def Tree.ok (d k : ℕ) : List Lin → Tree → Bool
  | cs, .empty lam => positive cs lam Lin.zero
  | cs, .hit h lamA lamZ => Nat.beq (h % d) 0 && Nat.ble (2 * k) h &&
      positive cs lamA (targetA d k h) && positive cs lamZ (targetZ d k h)
  | cs, .split s l r => Tree.ok d k (s :: cs) l && Tree.ok d k (s.negate :: cs) r

/-- A domain of the donor split with the trees of its types. -/
structure Domain where
  /-- The least scale. -/
  lo : NQ
  /-- The greatest scale. -/
  hi : NQ
  /-- The donor cutoff. -/
  c : Aff
  /-- The cap of case A. -/
  pi : Aff
  /-- Every type has `d k < M`. -/
  M : ℕ
  /-- The trees of the types `(d, k)`. -/
  trees : List ((ℕ × ℕ) × Tree)

/-- The constraints of the type `(d, k)`: `a - lo`, `hi - a`, `p - π(a)`, `w - d k p`,
`d (k + 1) p - w` and `c(a) - a - w`. -/
def Domain.base (D : Domain) (d k : ℕ) : List Lin :=
  [⟨SQ.negate (SQ.ofNQ D.lo), SQ.ofNat 1, SQ.ofNat 0, SQ.ofNat 0⟩,
    ⟨SQ.ofNQ D.hi, SQ.negate (SQ.ofNat 1), SQ.ofNat 0, SQ.ofNat 0⟩,
    ⟨SQ.negate D.pi.c₀, SQ.negate D.pi.c₁, SQ.ofNat 1, SQ.ofNat 0⟩,
    ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.negate (SQ.ofNat (d * k)), SQ.ofNat 1⟩,
    ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat (d * (k + 1)), SQ.negate (SQ.ofNat 1)⟩,
    ⟨D.c.c₀, SQ.sub D.c.c₁ (SQ.ofNat 1), SQ.ofNat 0, SQ.negate (SQ.ofNat 1)⟩]

/-- The type `(d, k)` has a tree that passes, and `d ∣ 420`. -/
def Domain.typeOK (D : Domain) (d k : ℕ) : Bool :=
  D.trees.any fun e => Nat.beq e.1.1 d && Nat.beq e.1.2 k && Nat.beq (420 % d) 0 &&
    e.2.ok d k (D.base d k)

/-- The checks at one end of the domain: `π > 0`, `c ≥ 0` and `c - a ≤ M π`. -/
def Domain.endOK (D : Domain) (x : NQ) : Bool :=
  SQ.lt (SQ.ofNat 0) (D.pi.eval x) && SQ.le (SQ.ofNat 0) (D.c.eval x) &&
    SQ.le (SQ.sub (D.c.eval x) (SQ.ofNQ x)) (SQ.nsmul D.M (D.pi.eval x))

/-- A domain passes: `0 < lo ≤ hi`, the checks at both ends, and every type with `d k < M`. -/
def Domain.ok (D : Domain) : Bool :=
  NQ.lt (NQ.ofNat 0) D.lo && NQ.le D.lo D.hi && D.endOK D.lo && D.endOK D.hi &&
    (List.range D.M).all fun d => (List.range D.M).all fun k =>
      Nat.beq d 0 || Nat.beq k 0 || Nat.ble D.M (d * k) || D.typeOK d k

end Erdos361.Certificates.T7Donors
