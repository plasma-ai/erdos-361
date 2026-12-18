module

public import Erdos361.Certificates.Cert8A.Checker

/-! # The row 6 checks on O1 without a saturated triple

The cutoff is `s = 37/84` and the benchmark is `T = 3/28`. The points of the rows are affine
functions `(c₀ + c₁ a) / 10080` of the least scale `a`. A case covers a scale interval `[lo, hi]`
in one branch of the donor:
mass at most `p₀` (`small`), step at least `8` (`wide`), step below `8` with `d k ≥ 8`
(`eight`), or an exact Lev type `(d, k, g, t)` with `d k ≤ 7` (`lev`, or `empty` when its
polytope is empty). Its weighted rows and a signed multiple `μ` of the donor mass `p` sum to
exactly `P(s)`, every gate of a row is nonnegative at both ends, and Farkas multipliers on the
branch constraints in `(a, p, w)` show that `T` minus the chord of the total cost and `μ p` is
nonnegative there, or that the constraints are infeasible.
-/

@[expose] public section

namespace Erdos361.Certificates.Row6O1

open Cert8A (Aff frac)

/-! ## Points -/

/-- A point `(c₀ + c₁ a) / 10080` on the grid. -/
structure Pt where
  /-- The slope, times `10080`. -/
  c₁ : ℤ
  /-- The constant term, times `10080`. -/
  c₀ : ℤ
  deriving DecidableEq

namespace Pt

/-- The sum. -/
def add (x y : Pt) : Pt := ⟨x.c₁ + y.c₁, x.c₀ + y.c₀⟩

/-- The difference. -/
def sub (x y : Pt) : Pt := ⟨x.c₁ - y.c₁, x.c₀ - y.c₀⟩

/-- The multiple `n x`. -/
def nsmul (n : ℕ) (x : Pt) : Pt := ⟨n * x.c₁, n * x.c₀⟩

end Pt

/-- An integer as a signed rational. -/
def sqInt : ℤ → SQ
  | .ofNat n => SQ.ofNat n
  | .negSucc n => SQ.negate (SQ.ofNat (n + 1))

/-- The point as an affine function. -/
def Pt.aff (x : Pt) : Aff := ⟨SQ.divNat (sqInt x.c₀) 10080, SQ.divNat (sqInt x.c₁) 10080⟩

/-- The scale `a`. -/
def pA : Pt := ⟨10080, 0⟩

/-- The constant `1`. -/
def pOne : Pt := ⟨0, 10080⟩

/-- The top `s - 4a` of the donor. -/
def pEdge : Pt := ⟨-40320, 4440⟩

/-- The span bound `s - 5a`. -/
def pWidth : Pt := ⟨-50400, 4440⟩

/-- The cutoff `s = 37/84`. -/
def pS : Pt := ⟨0, 4440⟩

/-- The constant `1` as a signed rational. -/
def one : SQ := SQ.ofNat 1

/-- The constant `-1`. -/
def neg1 : SQ := SQ.negate one

/-- The cutoff `s = 37/84`. -/
def sS : SQ := frac 37 84

/-- The benchmark `T = 3/28`. -/
def sT : SQ := frac 3 28

/-- The scale `a` as an affine function. -/
def aA : Aff := Aff.scale one

/-- The constant `1` as an affine function. -/
def aOne : Aff := Aff.const one

/-! ## Rows -/

/-- A row of the donor certificate. -/
inductive Row
  /-- `P v - P u ≤ (v - u)₊`. -/
  | site (u v : Pt)
  /-- `P u ≤ (u - a)₊`. -/
  | zero (u : Pt)
  /-- `-P u ≤ 0`. -/
  | pos (u : Pt)
  /-- Translation by `m x_n`. -/
  | translate (m : ℕ) (u v : Pt)
  /-- Translation by `m x_n` and reflection in `n`. -/
  | reflect (m : ℕ) (u v : Pt)
  /-- `h`-fold sums shifted by `m x_n`. -/
  | sumgrowth (h m : ℕ) (u v : Pt)
  /-- `h`-fold sums shifted by `m x_n`, reflected in `n`. -/
  | sumreflect (h m : ℕ) (u v : Pt)
  /-- The donor density on a subinterval of `[a, s - 4a]`. -/
  | density (u v : Pt)
  /-- The donor mass `p ≤ (s - 5a) / (d k)`. -/
  | capmass
  /-- Lev growth of the `h`-fold donor sums shifted by `(m - h) x_n`. -/
  | growth (m h : ℕ)
  /-- Monotonicity of the window mass at `a`. -/
  | wmon (t u : Pt)
  /-- A pulled-back forbidden interval of family `kind`. -/
  | gap (u v : Pt) (kind K j p m i : ℕ)
  /-- The pair cap at the period `m x_n`. -/
  | pair (m : ℕ) (t u : Pt)
  /-- The unsaturated triples of index `4` at the period `x_n`. -/
  | T4 (t u v : Pt)
  /-- The purity bound for triples at the period `m x_n`, trimmed to the pure budget. -/
  | pure (m : ℕ) (t u v : Pt)
  /-- The purity bound for triples at the period `m x_n`, trimmed to `1 + m a`. -/
  | soft (m : ℕ) (t u v : Pt)
  /-- The repeated-slot triple at the period `m x_n`. -/
  | g31 (m j : ℕ) (t v : Pt)

/-- The window `(t - m a, t]` with coefficient `c`. -/
def win (t : Pt) (m : ℕ) (c : SQ) : List (Pt × SQ) :=
  [(t, c), (t.sub (pA.nsmul m), SQ.negate c)]

/-- Lev's growth weight `∑_{i ≤ h} min(i, k)`. -/
def wgt (k h : ℕ) : ℕ := ((List.range h).map fun i => min (i + 1) k).sum

/-- The terms `c P(x)` of a row, for the Lev parameter `k`. -/
def Row.terms (k : ℕ) : Row → List (Pt × SQ)
  | .site u v => [(v, one), (u, neg1)]
  | .zero u => [(u, one)]
  | .pos u => [(u, neg1)]
  | .translate m u v =>
      [(v, one), (u, neg1), (u.add (pA.nsmul m), one), (v.add (pA.nsmul m), neg1)]
  | .reflect m u v =>
      [(v, one), (u, neg1), ((pOne.sub (pA.nsmul m)).sub u, one),
        ((pOne.sub (pA.nsmul m)).sub v, neg1)]
  | .sumgrowth h m u v =>
      [(v, SQ.ofNat h), (u, SQ.negate (SQ.ofNat h)), ((u.nsmul h).add (pA.nsmul m), one),
        ((v.nsmul h).add (pA.nsmul m), neg1)]
  | .sumreflect h m u v =>
      [(v, SQ.ofNat h), (u, SQ.negate (SQ.ofNat h)),
        (pOne.sub ((u.nsmul h).add (pA.nsmul m)), one),
        (pOne.sub ((v.nsmul h).add (pA.nsmul m)), neg1)]
  | .density u v => [(v, one), (u, neg1)]
  | .capmass => [(pEdge, one)]
  | .growth m h =>
      [(pEdge, SQ.ofNat (wgt k h)), (pA.nsmul m, one), ((pA.nsmul m).add (pWidth.nsmul h), neg1)]
  | .wmon t u => win t 1 one ++ win u 1 neg1
  | .gap u v _ _ _ _ _ _ => [(v, one), (u, neg1)]
  | .pair m t u => win t m one ++ win u m one
  | .T4 t u v => win t 1 one ++ win u 1 one ++ win v 1 one
  | .pure m t u v => win t m one ++ win u m one ++ win v m one
  | .soft m t u v => win t m one ++ win u m one ++ win v m one
  | .g31 m j t v => win t m (SQ.ofNat j) ++ win v m (SQ.ofNat (3 - j))

/-- The purity excesses `b - 1 - Y` and `b - 1 - 2Y + (s - 4a)` of a triple of total `b` at the
period `Y = m a`. -/
def purity (m : ℕ) (t u v : Pt) : Aff × Aff :=
  let b := (t.aff.add u.aff).add v.aff
  let y := (pA.nsmul m).aff
  ((b.sub aOne).sub y, ((b.sub aOne).sub (Aff.smul (SQ.ofNat 2) y)).add pEdge.aff)

/-- The cost of a row: a base and maxima `max(0, f₁, …)`, for the density step `d` and the
donor bound `d k`. -/
def Row.cost (d dk : ℕ) : Row → Aff × List (List Aff)
  | .site u v => (Aff.const (SQ.ofNat 0), [[v.aff.sub u.aff]])
  | .zero u => (Aff.const (SQ.ofNat 0), [[u.aff.sub aA]])
  | .reflect _ u v => (v.aff.sub u.aff, [])
  | .sumreflect h _ u v => (Aff.smul (SQ.ofNat h) (v.aff.sub u.aff), [])
  | .density u v => (Aff.smul (frac 1 d) (v.aff.sub u.aff), [])
  | .capmass => (Aff.smul (frac 1 dk) pWidth.aff, [])
  | .pair m t u =>
      (Aff.smul (frac 1 2) (pA.nsmul m).aff,
        [[(t.aff.add u.aff).sub (Aff.smul (frac 1 2) (aOne.add (pA.nsmul m).aff))]])
  | .T4 t u v =>
      (aA, [[((t.aff.add u.aff).add v.aff).sub
        ((Aff.const (SQ.mul (SQ.ofNat 3) sS)).sub (Aff.smul (SQ.ofNat 4) aA))]])
  | .pure m t u v => ((pA.nsmul m).aff, [[(purity m t u v).1, (purity m t u v).2]])
  | .soft m t u v =>
      ((pA.nsmul m).aff, [[(purity m t u v).1], [Aff.smul (frac 1 8) (purity m t u v).2]])
  | .g31 m j t v =>
      let y := (pA.nsmul m).aff
      let b := (Aff.smul (SQ.ofNat j) t.aff).add (Aff.smul (SQ.ofNat (3 - j)) v.aff)
      let H := (aOne.sub b).add (Aff.smul (SQ.ofNat 2) y)
      (y, [[Aff.smul (frac 1 (8 * (j + 1)))
        ((Aff.smul (SQ.sub one (SQ.ofNat j)) y).add (Aff.smul (SQ.ofNat j) (t.aff.sub H)))]])
  | _ => (Aff.const (SQ.ofNat 0), [])

/-- The pieces of a pulled-back forbidden interval: lower ends, upper ends and static gates.
Family 2 uses `τ ∈ {s, (1 + (2K - 1) a)/4, (K + 1) a}` and `δ = T - K a / 4`; family 3 at `s`
the ends `a, (4s - 1)/(2K - 1), (s - a)/K` and `4T/K`; family 3 with the shells reflected in
`n - j z - p x` the ends `a, (1 - 4a)/(2K + 1), (1 - 4T - 2p a)/(K - 1 + 2j)` and
`(4s - 1)/(2K - 1), (2 - 4s + 4T - 2p a)/(K + 2j)`. The pullback maps `f` to `(f - i a)/m`. -/
def gapPieces (kind K j p m i : ℕ) : List Aff × List Aff × List Aff :=
  let pull := fun f : Aff => Aff.smul (frac 1 m) (f.sub (Aff.smul (SQ.ofNat i) aA))
  let fourS1 := SQ.sub (SQ.mul (SQ.ofNat 4) sS) one
  let topT := (Aff.const (SQ.sub one (SQ.mul (SQ.ofNat 4) sT))).sub
    (Aff.smul (SQ.ofNat (2 * p)) aA)
  match kind with
  | 2 =>
      let δ := (Aff.const sT).sub (Aff.smul (frac K 4) aA)
      let lo := fun τ : Aff => (aOne.sub (Aff.smul (SQ.ofNat 2) τ)).sub (Aff.smul (SQ.ofNat 2) δ)
      ([lo (Aff.const sS), lo (Aff.smul (frac 1 4) (aOne.add (Aff.smul (SQ.ofNat (2 * K - 1)) aA))),
          lo (Aff.smul (SQ.ofNat (K + 1)) aA)].map pull,
        [(aOne.sub (Aff.const (SQ.mul (SQ.ofNat 2) sS))).add (Aff.smul (SQ.ofNat 2) δ)].map pull,
        [δ])
  | 3 =>
      ([aA, Aff.const (SQ.mul (frac 1 (2 * K - 1)) fourS1),
          Aff.smul (frac 1 K) ((Aff.const sS).sub aA)].map pull,
        [Aff.const (SQ.mul (frac 4 K) sT)].map pull, [])
  | _ =>
      (([aA, Aff.smul (frac 1 (2 * K + 1)) (aOne.sub (Aff.smul (SQ.ofNat 4) aA))] ++
          (if K - 1 + 2 * j = 0 then [] else [Aff.smul (frac 1 (K - 1 + 2 * j)) topT])).map pull,
        [Aff.const (SQ.mul (frac 1 (2 * K - 1)) fourS1),
          Aff.smul (frac 1 (K + 2 * j))
            ((Aff.const (SQ.add (SQ.sub (SQ.ofNat 2) (SQ.mul (SQ.ofNat 4) sS))
              (SQ.mul (SQ.ofNat 4) sT))).sub (Aff.smul (SQ.ofNat (2 * p)) aA))].map pull,
        if K - 1 + 2 * j = 0 then [Aff.smul neg1 topT] else [])

/-- The gates of a row: affine functions that must be nonnegative. -/
def Row.gates : Row → List Aff
  | .translate _ u v => [u.aff, v.aff.sub u.aff]
  | .reflect m u v => [u.aff, v.aff.sub u.aff, ((pOne.sub (pA.nsmul m)).sub v).aff]
  | .sumgrowth _ _ u v => [u.aff, v.aff.sub u.aff]
  | .sumreflect h m u v =>
      [u.aff, v.aff.sub u.aff, (pOne.sub ((v.nsmul h).add (pA.nsmul m))).aff]
  | .density u v => [u.aff.sub aA, pEdge.aff.sub v.aff, v.aff.sub u.aff]
  | .growth _ _ => [pWidth.aff]
  | .wmon t u => [u.aff.sub t.aff]
  | .gap u v kind K j p m i =>
      [v.aff.sub u.aff] ++ (gapPieces kind K j p m i).1.map (u.aff.sub ·) ++
        (gapPieces kind K j p m i).2.1.map (·.sub v.aff) ++ (gapPieces kind K j p m i).2.2
  | .pair _ t u => [t.aff, u.aff]
  | .T4 t u v => [t.aff.sub aA, u.aff.sub aA, v.aff.sub aA]
  | .pure _ t u v => [t.aff, u.aff, v.aff]
  | .soft _ t u v => [t.aff, u.aff, v.aff]
  | .g31 m j t v =>
      [t.aff.sub aA, aOne.sub t.aff, v.aff,
        (aOne.add (pA.nsmul m).aff).sub
          ((Aff.smul (SQ.ofNat j) t.aff).add (Aff.smul (SQ.ofNat (3 - j)) v.aff))] ++
        (if j = 2 then [(aOne.add (pA.nsmul m).aff).sub (Aff.smul (SQ.ofNat 2) v.aff)] else [])
  | _ => []

/-! ## Branches -/

/-- The branch of a case. -/
inductive Kind
  /-- Donor mass at most `p₀`. -/
  | small
  /-- Step at least `8`. -/
  | wide
  /-- Step below `8` with `d k ≥ 8`. -/
  | eight
  /-- The exact Lev type `(d, k, g, t)` with `d k ≤ 7`. -/
  | lev (d k g t : ℕ)
  /-- An exact Lev type with an empty polytope. -/
  | empty (d k g t : ℕ)

/-- The density step `d`, Lev parameter `k` and donor bound `d k` the rows of a branch use. -/
def Kind.prm : Kind → ℕ × ℕ × ℕ
  | .small => (1, 1, 1)
  | .wide => (8, 1, 8)
  | .eight => (1, 1, 8)
  | .lev d k _ _ => (d, k, d * k)
  | .empty d k _ _ => (d, k, d * k)

/-- The parameter checks of a row in a branch: purity needs a donor of step below `8`, the
donor bound a branch with `d k ≥ 8`, and the pair caps periods below `1`. -/
def Row.static (kd : Kind) : Row → Bool
  | .growth m h => Nat.ble 1 h && Nat.ble h m
  | .capmass => match kd with | .wide | .eight => true | _ => false
  | .pair m _ _ => Nat.ble 1 m && Nat.ble m 12
  | .pure m _ _ _ | .soft m _ _ _ => (match kd with | .eight | .lev .. => true | _ => false) &&
      Nat.ble 1 m && Nat.ble m 12
  | .g31 m j _ _ => Nat.ble 1 m && Nat.ble m 12 && (Nat.beq j 1 || Nat.beq j 2)
  | .gap _ _ kind K _ _ m _ => (Nat.beq kind 2 || Nat.beq kind 3 || Nat.beq kind 4) &&
      Nat.ble 1 K && Nat.ble 1 m
  | .sumgrowth h _ _ _ | .sumreflect h _ _ _ => Nat.ble 1 h
  | _ => true

/-- An affine function `c₀ + c_a a + c_p p + c_w w` of the scale, the donor mass and its span. -/
structure Aff3 where
  /-- The constant term. -/
  c₀ : SQ
  /-- The coefficient of `a`. -/
  ca : SQ
  /-- The coefficient of `p`. -/
  cp : SQ
  /-- The coefficient of `w`. -/
  cw : SQ

/-- A constraint `c₀ + c_a a + c_p p + c_w w ≥ 0` with natural coefficients and signs. -/
def con (c₀ ca cp cw : SQ) : Aff3 := ⟨c₀, ca, cp, cw⟩

/-- The Lev constraints of the type `(d, k, g, t)`: for every arity `2k ≤ h ≤ 13` with
`d/g ∣ h`, the block ends below the target if `h ≤ t`, and starts above it otherwise. -/
def levCons (d k g t : ℕ) : List Aff3 :=
  ((List.range 14).filter fun h => Nat.ble (2 * k) h && Nat.beq (h % (d / g)) 0).map fun h =>
    if h ≤ t then
      con one (SQ.negate (SQ.ofNat h)) (SQ.negate (SQ.ofNat (k * (k + 1) * d)))
        (SQ.sub (SQ.ofNat (2 * k)) (SQ.ofNat h))
    else
      con neg1 (SQ.ofNat h) (SQ.negate (SQ.ofNat (k * (k + 1) * d))) (SQ.ofNat (2 * k))

/-- The constraints of a branch on `[lo, hi]`: the scale interval and `p ≥ 0`; `p ≤ p₀` for a
small donor; for a Lev type `p ≥ p₀`, `w ≤ s - 5a`, `d k p ≤ w ≤ d (k + 1) p` and its Lev
constraints. -/
def Kind.cons (kd : Kind) (lo hi p0 : NQ) : List Aff3 :=
  [con (SQ.negate (SQ.ofNQ lo)) one (SQ.ofNat 0) (SQ.ofNat 0),
    con (SQ.ofNQ hi) neg1 (SQ.ofNat 0) (SQ.ofNat 0),
    con (SQ.ofNat 0) (SQ.ofNat 0) one (SQ.ofNat 0)] ++
  match kd with
  | .small => [con (SQ.ofNQ p0) (SQ.ofNat 0) neg1 (SQ.ofNat 0)]
  | .lev d k g t | .empty d k g t =>
      [con (SQ.negate (SQ.ofNQ p0)) (SQ.ofNat 0) one (SQ.ofNat 0),
        con sS (SQ.negate (SQ.ofNat 5)) (SQ.ofNat 0) neg1,
        con (SQ.ofNat 0) (SQ.ofNat 0) (SQ.negate (SQ.ofNat (d * k))) one,
        con (SQ.ofNat 0) (SQ.ofNat 0) (SQ.ofNat (d * (k + 1))) neg1] ++ levCons d k g t
  | _ => []

/-! ## Cases -/

/-- A case: a branch on `[lo, hi]` with its weighted rows, the multiple `μ` of the donor mass,
and the Farkas multipliers of the branch constraints. -/
structure Case where
  /-- The branch. -/
  kind : Kind
  /-- The least scale of the interval. -/
  lo : NQ
  /-- The greatest scale of the interval. -/
  hi : NQ
  /-- The donor mass threshold. -/
  p0 : NQ
  /-- The weighted rows. -/
  rows : List (NQ × Row)
  /-- The multiple of the donor mass. -/
  mu : SQ
  /-- The Farkas multipliers. -/
  lam : List NQ

/-- The signed rationals `x` and `y` are equal. -/
def eqv (x y : SQ) : Bool := SQ.le x y && SQ.le y x

/-- Add the term `c P(x)` to a list of terms with distinct points. -/
def addTerm (t : Pt × SQ) : List (Pt × SQ) → List (Pt × SQ)
  | [] => [t]
  | e :: rest => if e.1 = t.1 then (e.1, SQ.add e.2 t.2) :: rest else e :: addTerm t rest

/-- All terms of a case: its weighted rows and `μ P(s - 4a)`. -/
def Case.terms (c : Case) : List (Pt × SQ) :=
  (pEdge, c.mu) :: c.rows.flatMap fun r =>
    (r.2.terms c.kind.prm.2.1).map fun t => (t.1, SQ.mul (SQ.ofNQ r.1) t.2)

/-- The terms sum to exactly `P(s)`. -/
def Case.cancels (c : Case) : Bool :=
  let m := c.terms.foldr addTerm []
  (m.all fun e => eqv e.2 (if e.1 = pS then one else SQ.ofNat 0)) &&
    Nat.beq (m.filter fun e => e.1 = pS).length 1

/-- The larger of two signed rationals. -/
def sqMax (x y : SQ) : SQ := cond (SQ.le x y) y x

/-- `max(0, f₁, …)` at the scale `x`. -/
def partAt (fs : List Aff) (x : NQ) : SQ := fs.foldr (fun f m => sqMax (f.eval x) m) (SQ.ofNat 0)

/-- The cost of a row at the scale `x`. -/
def rowCostAt (c : Aff × List (List Aff)) (x : NQ) : SQ :=
  c.2.foldr (fun fs t => SQ.add (partAt fs x) t) (c.1.eval x)

/-- The total weighted cost of a case at the scale `x`. -/
def Case.costAt (c : Case) (x : NQ) : SQ :=
  c.rows.foldr (fun r t => SQ.add (SQ.mul (SQ.ofNQ r.1)
    (rowCostAt (r.2.cost c.kind.prm.1 c.kind.prm.2.2) x)) t) (SQ.ofNat 0)

/-- The sum `∑ λᵢ rᵢ` of the branch constraints. -/
def comb (lam : List NQ) (cons : List Aff3) : Aff3 :=
  (lam.zip cons).foldr (fun lr t => ⟨SQ.add (SQ.mul (SQ.ofNQ lr.1) lr.2.c₀) t.c₀,
    SQ.add (SQ.mul (SQ.ofNQ lr.1) lr.2.ca) t.ca, SQ.add (SQ.mul (SQ.ofNQ lr.1) lr.2.cp) t.cp,
    SQ.add (SQ.mul (SQ.ofNQ lr.1) lr.2.cw) t.cw⟩) ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat 0⟩

/-- The inverse of a positive rational. -/
def inv (q : NQ) : NQ := ⟨q.den, q.num - 1⟩

/-- The target `T - chord - μ p`: the chord through the total costs at `lo` and `hi`. -/
def Case.target (c : Case) : Aff3 :=
  let v₀ := c.costAt c.lo
  let slope := SQ.mul (SQ.sub (c.costAt c.hi) v₀) (SQ.ofNQ (inv (NQ.tsub c.hi c.lo)))
  ⟨SQ.add (SQ.sub sT v₀) (SQ.mul slope (SQ.ofNQ c.lo)), SQ.negate slope, SQ.negate c.mu,
    SQ.ofNat 0⟩

/-- The check of a case. An empty branch has infeasible constraints; any other has rows that
its branch allows, gates nonnegative at both ends, terms summing to `P(s)`, and
`T - chord - μ p` a nonnegative combination of its constraints plus a nonnegative constant. -/
def Case.ok (c : Case) : Bool :=
  let r := comb c.lam (c.kind.cons c.lo c.hi c.p0)
  Nat.beq c.lam.length (c.kind.cons c.lo c.hi c.p0).length &&
  match c.kind with
  | .empty .. => eqv r.ca (SQ.ofNat 0) && eqv r.cp (SQ.ofNat 0) && eqv r.cw (SQ.ofNat 0) &&
      SQ.lt r.c₀ (SQ.ofNat 0)
  | _ => NQ.lt c.lo c.hi &&
      (c.rows.all fun w => w.2.static c.kind &&
        w.2.gates.all fun g => SQ.le (SQ.ofNat 0) (g.eval c.lo) &&
          SQ.le (SQ.ofNat 0) (g.eval c.hi)) &&
      c.cancels &&
      eqv (SQ.sub c.target.ca r.ca) (SQ.ofNat 0) && eqv (SQ.sub c.target.cp r.cp) (SQ.ofNat 0) &&
      eqv (SQ.sub c.target.cw r.cw) (SQ.ofNat 0) && SQ.le r.c₀ c.target.c₀

/-! ## Coverage -/

/-- The exact Lev types with `d k ≤ 7`: `d ≤ 7`, `k ≤ 7/d`, `g ∣ d`, and
the threshold `t = 0` or an arity `2k ≤ t ≤ 13` with `d/g ∣ t`. -/
def levTypes : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 7).flatMap fun d' =>
    (List.range (7 / (d' + 1))).flatMap fun k' =>
      ((List.range (d' + 1)).filter fun g' => Nat.beq ((d' + 1) % (g' + 1)) 0).flatMap fun g' =>
        (0 :: (List.range 14).filter fun h => Nat.ble (2 * (k' + 1)) h &&
          Nat.beq (h % ((d' + 1) / (g' + 1))) 0).map fun t => (d' + 1, k' + 1, g' + 1, t)

/-- The Lev type of a branch. -/
def Kind.type : Kind → Option (ℕ × ℕ × ℕ × ℕ)
  | .lev d k g t | .empty d k g t => some (d, k, g, t)
  | _ => none

/-- An interval `[lo, hi]` with threshold `p₀`: its small, eight and Lev cases pass, cover their
branches and the Lev types in order. -/
def intervalOK (lo hi p0 : NQ) (small eight : Case) (levs : List Case) : Bool :=
  (match small.kind with | .small => true | _ => false) &&
  (match eight.kind with | .eight => true | _ => false) &&
  ((small :: eight :: levs).all fun c => c.ok && NQ.le c.lo lo && NQ.le hi c.hi &&
    NQ.le c.p0 p0 && NQ.le p0 c.p0) &&
  levs.map (fun c => c.kind.type) == levTypes.map some

/-- A chain of wide cases covers `[lo, hi]`. -/
def wideCovers (lo hi : NQ) : List Case → Bool
  | [] => false
  | c :: rest => (match c.kind with | .wide => true | _ => false) && c.ok && NQ.le c.lo lo &&
      (NQ.le hi c.hi || wideCovers c.hi hi rest)

end Erdos361.Certificates.Row6O1
