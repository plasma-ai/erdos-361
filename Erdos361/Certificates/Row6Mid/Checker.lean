module

public import Erdos361.Certificates.T7Phase.Checker

/-! # Phase-cell checker for the row 6 mid-range cells at 37/84

A mid-range cell bounds `P(37/84)` by `3/28` for every least scale `a` in `[lo, hi]`.
Its `T7Phase` group records the affine edges `b + m a` from `s = 37/84` down to `a`, the
forbidden pieces, the knots and, for each subcell between consecutive knots, the strips of the
phase band `[0, a]` with the positions of the two rays `1/2 + ξ + j a` and `1/2 - ξ + j a`.
`Cert8A.holesOK` and `Cert8A.stripsOK` check the pieces and the strips. Since `1/2 - s < a`, a ray
may hold a position at level `0`. Every level is at most `0`, so the two rays still conflict.

A cell holds its branch of the case split on saturated triples, its weighted rows, the residual
weights of its bins and the value of every configuration of its group. The branch is a pair: the
triple rows use the triples whose cutoffs sum to at most `σ_q = 3s - q a` for `q = tq`, and the
density rows lie below the purity height `H_q = 1 - 3s + (q + 2) a` for `q = dq`. The rows are
the pair cap at the least scale, the growth and reflect rows, the pure and repeated-slot triples
at the period `k x`, the triple rows and the density rows. Their costs are affine plus positive
parts of affine functions, and their gates are affine, checked at both ends of the cell. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Mid

open Cert8A (Aff frac ind costAt level holesOK phaseSum Signed)
open T7Phase (Group affEq configValue)

/-- The cutoff `37/84`. -/
def cutoff : NQ := ⟨37, 83⟩

/-- The benchmark `3/28`. -/
def bench : NQ := ⟨3, 27⟩

/-- A row of the weighted dual over the bins `(E (r + 1), E r]` for `r < K`. A window is a pair
`(i, i')` of edges, the bins from `i` to `i'`. -/
inductive Row where
  /-- The pair cap at the least scale. -/
  | pair (w v : ℕ × ℕ)
  /-- The growth row: `h` times the bins `[i, j)` less the bins `[g, l)`, shifted by `p x`. -/
  | growth (i j h p g l : ℕ)
  /-- The reflect row: `h` times the bins `[i, j)` plus the bins `[g, l)`, shifted by `p x`. -/
  | reflect (i j h p g l : ℕ)
  /-- The pure triple of the window `w` at the period `k x`. -/
  | pure (k : ℕ) (w : ℕ × ℕ)
  /-- The repeated-slot triple: `j` copies of the window `w` and `3 - j` of `v` at the period `k x`,
  with the hole count `W = k a` or, if `tail`, `W = t - a`. -/
  | g31 (k j : ℕ) (w v : ℕ × ℕ) (tail : Bool)
  /-- The triple of least windows `u`, `v`, `w` with tops summing to at most `σ_q`. -/
  | triple (u v w : ℕ × ℕ)
  /-- The density row on the bins from `i` to `i'`, below the purity height `H_q`. -/
  | dens (i i' : ℕ)

/-- A cell of a group. -/
structure Cell where
  /-- The index `q` of the triple rows, if any. -/
  tq : Option ℕ
  /-- The index `q` of the density rows, if any. -/
  dq : Option ℕ
  /-- The rows and their multipliers. -/
  rows : List (Row × NQ)
  /-- The denominator of the ray weights. -/
  wden : ℕ
  /-- The weight of each ray on every bin, times `wden`, as `pos - neg`. -/
  weights : List Signed
  /-- The claimed value of each configuration of the group, times `wden`. -/
  values : List ℕ

/-! ## Rows -/

/-- The triple budget `σ_q = 3s - q a`. -/
def sigmaAt (s : NQ) (q : ℕ) : Aff := ⟨SQ.nsmul 3 (SQ.ofNQ s), SQ.negate (SQ.ofNat q)⟩

/-- The purity height `H_q = 1 - 3s + (q + 2) a`. -/
def heightAt (s : NQ) (q : ℕ) : Aff :=
  ⟨SQ.sub (SQ.ofNat 1) (SQ.nsmul 3 (SQ.ofNQ s)), SQ.ofNat (q + 2)⟩

abbrev sigma := sigmaAt cutoff
abbrev height := heightAt cutoff

/-- The indices and gates of a row at both ends of the scale interval. -/
def Row.okAt (s : NQ) (g : Group) (c : Cell) : Row → Bool
  | .pair w v => g.windowOK 1 w && g.windowOK 1 v
  | .growth i j h _ gg l => Nat.ble i j && Nat.ble j g.K && Nat.ble gg l && Nat.ble l g.K &&
      Nat.ble 1 h
  | .reflect i j h _ gg l => Nat.ble i j && Nat.ble j g.K && Nat.ble gg l && Nat.ble l g.K &&
      Nat.ble 1 h
  | .pure k w => Nat.ble 1 k && g.windowOK k w &&
      g.affLe (Aff.scale (SQ.ofNat k)) (g.edge w.1) &&
      g.affLe (Aff.smul (SQ.ofNat 3) (g.edge w.1)) ⟨SQ.ofNat 1, SQ.ofNat k⟩ &&
      g.affLe (Aff.scale (SQ.ofNat k))
        (Aff.smul (SQ.ofNat 6) (Aff.add (Aff.sub (Aff.const (SQ.ofNat 1))
          (Aff.smul (SQ.ofNat 4) (g.edge w.1))) (Aff.scale (SQ.ofNat (3 * k)))))
  | .g31 k j w v _ => Nat.ble 1 k && (Nat.beq j 1 || Nat.beq j 2) && g.windowOK k w &&
      g.windowOK k v && g.affLe (g.edge w.1) (Aff.const (SQ.ofNat 1)) &&
      g.affLe (Aff.add (Aff.smul (SQ.ofNat j) (g.edge w.1))
        (Aff.smul (SQ.ofNat (3 - j)) (g.edge v.1))) ⟨SQ.ofNat 1, SQ.ofNat k⟩ &&
      (Nat.beq j 1 || g.affLe (Aff.smul (SQ.ofNat 2) (g.edge v.1)) ⟨SQ.ofNat 1, SQ.ofNat k⟩)
  | .triple u v w => g.windowOK 1 u && g.windowOK 1 v && g.windowOK 1 w &&
      (match c.tq with
        | some q => g.affLe (g.topSum [u, v, w]) (sigmaAt s q)
        | none => false)
  | .dens i i' => Nat.ble i i' && Nat.ble i' g.K &&
      (match c.dq with
        | some q => g.affLe (g.edge i) (heightAt s q) &&
            g.affLe (sigmaAt s q) ⟨SQ.ofNat 1, SQ.ofNat 1⟩
        | none => false)

abbrev Row.ok (g : Group) (c : Cell) (r : Row) : Bool := r.okAt cutoff g c

/-- The coefficient of a row on the bin `r`. -/
def Row.coef : Row → ℕ → SQ
  | .pair w v, r => SQ.ofNat (ind w.1 w.2 r + ind v.1 v.2 r)
  | .growth i j h _ g l, r => SQ.sub (SQ.ofNat (h * ind i j r)) (SQ.ofNat (ind g l r))
  | .reflect i j h _ g l, r => SQ.ofNat (h * ind i j r + ind g l r)
  | .pure _ w, r => SQ.ofNat (ind w.1 w.2 r)
  | .g31 _ j w v _, r => SQ.ofNat (j * ind w.1 w.2 r + (3 - j) * ind v.1 v.2 r)
  | .triple u v w, r => SQ.ofNat (ind u.1 u.2 r + ind v.1 v.2 r + ind w.1 w.2 r)
  | .dens i i', r => SQ.ofNat (ind i i' r)

/-- The cost of a row: an affine part plus the positive parts of affine terms. -/
def Row.cost (g : Group) : Row → Aff × List Aff
  | .pair w v => (Aff.scale (frac 1 2), [Aff.sub (Aff.add (g.edge w.1) (g.edge v.1))
      ⟨frac 1 2, frac 1 2⟩])
  | .growth i j h p gg l =>
      (Aff.const (SQ.ofNat 0),
        [Aff.sub (Aff.add (Aff.smul (SQ.ofNat h) (g.edge i)) (Aff.scale (SQ.ofNat p)))
          (g.edge gg),
         Aff.sub (g.edge l)
          (Aff.add (Aff.smul (SQ.ofNat h) (g.edge j)) (Aff.scale (SQ.ofNat p)))])
  | .reflect i j h p gg l =>
      (Aff.sub (Aff.smul (SQ.ofNat h) (g.edge i)) (Aff.smul (SQ.ofNat h) (g.edge j)),
        [Aff.sub (Aff.sub (Aff.const (SQ.ofNat 1))
          (Aff.add (Aff.smul (SQ.ofNat h) (g.edge i)) (Aff.scale (SQ.ofNat p))))
          (g.edge l),
         Aff.add (Aff.sub (g.edge gg) (Aff.const (SQ.ofNat 1)))
          (Aff.add (Aff.smul (SQ.ofNat h) (g.edge j)) (Aff.scale (SQ.ofNat p)))])
  | .pure k _ => (Aff.scale (frac k 3), [])
  | .g31 k j w v tail =>
      let y := Aff.scale (SQ.ofNat k)
      let t := g.edge w.1
      let W := cond tail (Aff.sub t (Aff.scale (SQ.ofNat 1))) y
      -- `(1 - 2j) y + j W + j (t - H)` with `H = 1 - j t - (3 - j) T + 2 y`
      (y, [Aff.smul (frac 1 (8 * (j + 1)))
        (Aff.add (Aff.add (Aff.sub (Aff.smul (SQ.sub (SQ.ofNat 1) (SQ.ofNat (2 * j))) y)
            (Aff.smul (SQ.ofNat (2 * j)) y))
          (Aff.smul (SQ.ofNat j) W))
          (Aff.smul (SQ.ofNat j) (Aff.sub (Aff.smul (SQ.ofNat (j + 1)) t)
            (Aff.sub (Aff.const (SQ.ofNat 1)) (Aff.smul (SQ.ofNat (3 - j)) (g.edge v.1))))))])
  | .triple _ _ _ => (Aff.scale (SQ.ofNat 1), [])
  | .dens i i' => (Aff.smul (frac 1 8) (Aff.sub (g.edge i) (g.edge i')), [])

/-- The weighted cost of the rows at `x`. -/
def Cell.rowsCost (c : Cell) (g : Group) (x : NQ) : SQ :=
  c.rows.foldr (fun r t => SQ.add (SQ.mul (SQ.ofNQ r.2) (costAt (r.1.cost g) x)) t) (SQ.ofNat 0)

/-- The weighted coefficient of the rows on the bin `r`. -/
def Cell.rowsCoef (c : Cell) (r : ℕ) : SQ :=
  c.rows.foldr (fun w t => SQ.add (SQ.mul (SQ.ofNQ w.2) (w.1.coef r)) t) (SQ.ofNat 0)

/-! ## A group -/

/-- The exact values at a knot. -/
def frameOKAt (s B : NQ) (g : Group) (fr : Cert8A.Frame) : Bool :=
  Nat.ble 1 fr.Q && Nat.beq (fr.Q % 2) 0 && NQ.le (NQ.ofNat fr.a) (NQ.nsmul fr.Q fr.x) &&
    NQ.le (NQ.nsmul fr.Q fr.x) (NQ.ofNat fr.a) &&
    Nat.beq fr.edges.length (g.K + 1) &&
    (List.range (g.K + 1)).all (fun r => SQ.le (SQ.ofNat (fr.edges.getD r 0))
      (SQ.nsmul fr.Q ((g.edge r).eval fr.x)) && SQ.le (SQ.nsmul fr.Q ((g.edge r).eval fr.x))
      (SQ.ofNat (fr.edges.getD r 0))) &&
    holesOK s B fr.x fr.Q g.holes fr.pieces

abbrev frameOK := frameOKAt cutoff bench

/-- A group passes: the edges run from the cutoff down to the scale, the knots run from `lo`
to `hi`, every knot is exact, the configurations lie at or below the origin level, and the
strips of every subcell hold. -/
def groupOKAt (s B : NQ) (g : Group) : Bool :=
  NQ.lt (NQ.ofNat 0) g.lo && NQ.lt g.lo g.hi && Nat.ble 2 g.edges.length &&
    affEq (g.edge 0) (Aff.const (SQ.ofNQ s)) &&
    affEq (g.edge g.K) (Aff.scale (SQ.ofNat 1)) &&
    NQ.le (g.frames.headD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x g.lo &&
    NQ.le g.lo (g.frames.headD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x &&
    NQ.le (g.frames.getLastD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x g.hi &&
    NQ.le g.hi (g.frames.getLastD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x &&
    (g.frames.zip g.frames.tail).all (fun ff => NQ.lt ff.1.x ff.2.x) &&
    (List.range g.K).all (fun r => g.affLe (g.edge (r + 1)) (g.edge r)) &&
    g.frames.all (frameOKAt s B g) &&
    g.configs.all (fun cfg => Nat.beq cfg.length 2 &&
      cfg.all fun rc => Nat.ble rc.top level) &&
    g.subcellsOK g.frames g.subcells

abbrev groupOK := groupOKAt cutoff bench

/-! ## A cell -/

/-- The bound at one knot: the row costs plus the strip sum are at most `B`. -/
def Cell.boundOKAt (c : Cell) (B : NQ) (g : Group) (fr : Cert8A.Frame) (cuts cfgs : List ℕ) : Bool :=
  SQ.le (SQ.add (c.rowsCost g fr.x)
    (SQ.ofNQ (NQ.ofFrac (phaseSum c.values cuts cfgs) (c.wden * fr.Q)))) (SQ.ofNQ B)

abbrev Cell.boundOK (c : Cell) := c.boundOKAt bench

/-- The bounds at both knots of every subcell. -/
def Cell.boundsOKAt (c : Cell) (B : NQ) (g : Group) : List Cert8A.Frame → List Cert8A.Subcell → Bool
  | f₀ :: f₁ :: fs, sub :: subs =>
      c.boundOKAt B g f₀ (sub.cuts.map Prod.fst) sub.cfgs &&
        c.boundOKAt B g f₁ (sub.cuts.map Prod.snd) sub.cfgs && c.boundsOKAt B g (f₁ :: fs) subs
  | _, _ => true

abbrev Cell.boundsOK (c : Cell) := c.boundsOKAt bench

/-- A cell passes against its group: its rows and their gates, the residual identity of the
weights, the values of the configurations and the bounds at the knots. -/
def Cell.okAt (c : Cell) (s B : NQ) (g : Group) : Bool :=
  c.rows.all (fun r => r.1.okAt s g c) &&
    Nat.ble 1 c.wden && Nat.beq c.weights.length g.K &&
    (List.range g.K).all (fun r =>
      let lam := SQ.sub (SQ.ofNat 1) (c.rowsCoef r)
      let w := c.weights.getD r (0, 0)
      SQ.le (SQ.nsmul c.wden lam) (SQ.nsmul 2 (SQ.sub (SQ.ofNat w.1) (SQ.ofNat w.2))) &&
        SQ.le (SQ.nsmul 2 (SQ.sub (SQ.ofNat w.1) (SQ.ofNat w.2))) (SQ.nsmul c.wden lam)) &&
    Nat.beq c.values.length g.configs.length &&
    (g.configs.zip c.values).all (fun cv =>
      Nat.ble (configValue c.weights cv.1).1 (cv.2 + (configValue c.weights cv.1).2)) &&
    c.boundsOKAt B g g.frames g.subcells

abbrev Cell.ok (c : Cell) := c.okAt cutoff bench

/-! ## Tilings -/

/-- The closed intervals `[l, h]`, in order, cover `[lo, hi]`: each starts at or below the
point reached so far. -/
def chainCovers (lo hi : NQ) : List (NQ × NQ) → Bool
  | [] => false
  | lh :: rest => NQ.le lh.1 lo && (NQ.le hi lh.2 || chainCovers lh.2 hi rest)

/-- A tiling of `[lo, hi]` in the branch `(tq, dq)`: its groups and cells pass, the cells have
the branch, and their scale intervals cover `[lo, hi]`. -/
def TilingAt (s B lo hi : NQ) (tq dq : Option ℕ) (cells : List (Group × Cell)) : Prop :=
  (∀ gc ∈ cells, groupOKAt s B gc.1 = true ∧ gc.2.okAt s B gc.1 = true ∧ gc.2.tq = tq ∧ gc.2.dq = dq) ∧
    chainCovers lo hi (cells.map fun gc => (gc.1.lo, gc.1.hi)) = true

abbrev Tiling := TilingAt cutoff bench

end Erdos361.Certificates.Row6Mid
