module

public import Erdos361.Certificates.Cert8A.Checker
public import Erdos361.Certificates.T7Windows.Checker

/-! # Phase-cell checker at 23/60

A cell bounds `P(23/60)` by `1/12` for every least scale `a` in `[lo, hi]`. Its bins have affine
edges `b + m a`, from `s = 23/60` down to `a`. Cells with the same scale interval and offsets
form a group. They share the edges, forbidden pieces, knots and, for every subcell between
consecutive knots, the strips of the phase band `[0, a]` with the positions of the two rays
`1/2 + ξ + j a` and `1/2 - ξ + j a` on each. The checks `Cert8A.holesOK` and `Cert8A.stripsOK`
use the edges of the group in place of the mesh.

A cell holds its density case, the donor mass `π(a)` of its donor rows, its weighted rows, the
residual weights of its bins and the value of every configuration of its group. The rows
include density rows `half` below the case floor `L`, dense words `dword` of three or four
slots above the case ceiling `D`, pair caps at the least scale and at the period `k x`,
growth and reflect rows, pure and repeated-slot triples at the period `k x`, the donor cap
and the Lev prefix. Their costs are affine plus positive parts of affine functions, or the
Lev prefix `P_Lev` of an edge, and their gates are affine, checked at both ends of the cell.
The two rays conflict, and both lie below the origin level, so the value of a configuration is
the best top segment of either ray. -/

@[expose] public section

namespace Erdos361.Certificates.T7Phase

open Cert8A (Aff frac ind costAt level holesOK holeEnds stripsOK phaseSum Signed sadd smax
  prefixValues listMax)

/-- The cutoff `23/60`. -/
def cutoff : NQ := ⟨23, 59⟩

/-- The benchmark `1/12`. -/
def bench : NQ := ⟨1, 11⟩

/-- The two rays `1/2 ± ξ`, with one weight group. -/
def rays : List Cert8A.Ray := [⟨1, 2, true, 0⟩, ⟨1, 2, false, 0⟩]

/-- A row of the weighted dual over the bins `(E (r + 1), E r]` for `r < K`. A window is a pair
`(i, i')` of edges, the bins from `i` to `i'`. -/
inductive Row where
  /-- The density row on the bins from `i` to `i'`, with the density `3/8` or, if `four`,
  `5/18`. -/
  | half (four : Bool) (i i' : ℕ)
  /-- The dense word of windows of the least scale, with three or, if `four`, four dense
  slots. -/
  | dword (four : Bool) (slots : List (ℕ × ℕ))
  /-- The pair cap at the least scale. -/
  | pair (w v : ℕ × ℕ)
  /-- The pair cap at the period `k x`, on windows of the period `k a`. -/
  | pairY (k : ℕ) (w v : ℕ × ℕ)
  /-- The growth row: `h` times the bins `[i, j)` less the bins `[g, l)`, shifted by `p x`. -/
  | growth (i j h p g l : ℕ)
  /-- The reflect row: `h` times the bins `[i, j)` plus the bins `[g, l)`, shifted by `p x`. -/
  | reflect (i j h p g l : ℕ)
  /-- The pure triple of the window `w` at the period `k x`. -/
  | pure (k : ℕ) (w : ℕ × ℕ)
  /-- The repeated-slot triple: `j` copies of the window `w` and `3 - j` of `v` at the period `k x`,
  with the hole count `W = k a` or, if `tail`, `W = t - a`. -/
  | g31 (k j : ℕ) (w v : ℕ × ℕ) (tail : Bool)
  /-- The donor cap on the bins from `i`, the cutoff of the donor, to `a`. -/
  | dcap (i : ℕ)
  /-- The Lev prefix on the bins from `i` to `a`. -/
  | lev (i : ℕ)

/-- The geometry of the cells of one scale interval and one list of offsets. -/
structure Group where
  /-- The least scale. -/
  lo : NQ
  /-- The greatest scale. -/
  hi : NQ
  /-- The bin edges, from the cutoff down to the least scale. -/
  edges : List Aff
  /-- The holes, as chains of pieces. -/
  holes : List (List Cert8A.Piece)
  /-- The knots. -/
  frames : List Cert8A.Frame
  /-- The subcells between consecutive knots. -/
  subcells : List Cert8A.Subcell
  /-- The configurations of the rays on the strips. -/
  configs : List (List Cert8A.RayCfg)

/-- A cell of a group. -/
structure Cell where
  /-- The case floor `L` and ceiling `D` of the onset of density `3/8`. -/
  case3 : Option Aff × Option Aff
  /-- The case floor `L` and ceiling `D` of the onset of density `5/18`. -/
  case4 : Option Aff × Option Aff
  /-- The donor mass `π(a)` of the donor rows. -/
  donor : Option Aff
  /-- The rows and their multipliers. -/
  rows : List (Row × NQ)
  /-- The denominator of the ray weights. -/
  wden : ℕ
  /-- The weight of each ray on every bin, times `wden`, as `pos - neg`. -/
  weights : List Signed
  /-- The claimed value of each configuration of the group, times `wden`. -/
  values : List ℕ

/-! ## Edges and windows -/

/-- The number of bins. -/
def Group.K (g : Group) : ℕ := g.edges.length - 1

/-- The edge `i`. -/
def Group.edge (g : Group) (i : ℕ) : Aff := g.edges.getD i ⟨SQ.ofNat 0, SQ.ofNat 0⟩

/-- Equal signed rationals. -/
def sqEq (u v : SQ) : Bool := SQ.le u v && SQ.le v u

/-- Equal affine functions. -/
def affEq (f g : Aff) : Bool := sqEq f.c₀ g.c₀ && sqEq f.c₁ g.c₁

/-- A test at both ends of the scale interval. -/
def Group.atEnds (g : Group) (p : NQ → Bool) : Bool := p g.lo && p g.hi

/-- `f ≤ g` at both ends. -/
def Group.affLe (g : Group) (f f' : Aff) : Bool :=
  g.atEnds fun x => SQ.le (f.eval x) (f'.eval x)

/-- The window `(E i', E i]` of the period `k a`: `E i' = E i - k a`, or `i' = K` and
`E i - k a ≤ a` at both ends. -/
def Group.windowOK (g : Group) (k : ℕ) (w : ℕ × ℕ) : Bool :=
  Nat.blt w.1 w.2 && Nat.ble w.2 g.K &&
    (affEq (g.edge w.2) (Aff.sub (g.edge w.1) (Aff.scale (SQ.ofNat k))) ||
      (Nat.beq w.2 g.K &&
        g.affLe (Aff.sub (g.edge w.1) (Aff.scale (SQ.ofNat k))) (Aff.scale (SQ.ofNat 1))))

/-! ## Rows -/

/-- The density of a half row. -/
def rho (four : Bool) : SQ := cond four (frac 5 18) (frac 3 8)

/-- The number of dense slots of a word. -/
def denseSlots (four : Bool) : ℕ := cond four 4 3

/-- The case of a density. -/
def Cell.case (c : Cell) (four : Bool) : Option Aff × Option Aff := cond four c.case4 c.case3

/-- The sum of the tops of a list of windows. -/
def Group.topSum (g : Group) (slots : List (ℕ × ℕ)) : Aff :=
  slots.foldr (fun w t => Aff.add (g.edge w.1) t) (Aff.const (SQ.ofNat 0))

/-- The number of windows whose top is at least `D` at both ends. -/
def Group.denseCount (g : Group) (Dc : Aff) (slots : List (ℕ × ℕ)) : ℕ :=
  slots.foldr (fun w t => cond (g.affLe Dc (g.edge w.1)) (t + 1) t) 0

/-- The indices and gates of a row at both ends of the scale interval. -/
def Row.ok (g : Group) (c : Cell) : Row → Bool
  | .half four i i' => Nat.ble i i' && Nat.ble i' g.K &&
      (match (c.case four).1 with
        | some L => g.affLe (g.edge i) L
        | none => false)
  | .dword four slots => slots.all (g.windowOK 1) &&
      g.affLe (g.topSum slots) ⟨SQ.ofNat 1, SQ.ofNat 1⟩ &&
      (match (c.case four).2 with
        | some Dc => Nat.ble (denseSlots four) (g.denseCount Dc slots)
        | none => false)
  | .pair w v => g.windowOK 1 w && g.windowOK 1 v
  | .pairY k w v => Nat.ble 1 k && g.windowOK k w && g.windowOK k v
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
  | .dcap i => Nat.blt i g.K &&
      (match c.donor with
        | some π => g.atEnds fun x => SQ.lt (SQ.ofNat 0) (π.eval x)
        | none => false)
  | .lev i => Nat.blt i g.K

/-- The coefficient of a row on the bin `r`. -/
def Row.coef (K : ℕ) : Row → ℕ → SQ
  | .half _ i i', r => SQ.ofNat (ind i i' r)
  | .dword _ slots, r => SQ.ofNat (slots.foldr (fun w t => ind w.1 w.2 r + t) 0)
  | .pair w v, r => SQ.ofNat (ind w.1 w.2 r + ind v.1 v.2 r)
  | .pairY _ w v, r => SQ.ofNat (ind w.1 w.2 r + ind v.1 v.2 r)
  | .growth i j h _ g l, r => SQ.sub (SQ.ofNat (h * ind i j r)) (SQ.ofNat (ind g l r))
  | .reflect i j h _ g l, r => SQ.ofNat (h * ind i j r + ind g l r)
  | .pure _ w, r => SQ.ofNat (ind w.1 w.2 r)
  | .g31 _ j w v _, r => SQ.ofNat (j * ind w.1 w.2 r + (3 - j) * ind v.1 v.2 r)
  | .dcap i, r => SQ.ofNat (ind i K r)
  | .lev i, r => SQ.ofNat (ind i K r)

/-- The cost of a row other than the Lev prefix: an affine part plus the positive parts of
affine terms. -/
def Row.cost (g : Group) (c : Cell) : Row → Aff × List Aff
  | .half four i i' => (Aff.smul (rho four) (Aff.sub (g.edge i) (g.edge i')), [])
  | .dword _ _ => (Aff.scale (SQ.ofNat 1), [])
  | .pair w v => (Aff.scale (frac 1 2), [Aff.sub (Aff.add (g.edge w.1) (g.edge v.1))
      ⟨frac 1 2, frac 1 2⟩])
  | .pairY k w v => (Aff.scale (frac k 2), [Aff.sub (Aff.add (g.edge w.1) (g.edge v.1))
      ⟨frac 1 2, frac k 2⟩])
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
  | .dcap _ => (c.donor.getD (Aff.const (SQ.ofNat 0)), [])
  | .lev _ => (Aff.const (SQ.ofNat 0), [])

/-- The nonnegative part of a signed rational, as a rational. -/
def SQ.toNQ (q : SQ) : NQ := NQ.tsub q.pos q.neg

/-- The Lev prefix of a Lev row at the scale `x`. -/
def Row.levCost (g : Group) (x : NQ) : Row → SQ
  | .lev i => SQ.ofNQ (T7Windows.Kernel.plevQ (SQ.toNQ ((g.edge i).eval x)))
  | _ => SQ.ofNat 0

/-- The Lev indices of a Lev row at the scale `x` are checked. -/
def Row.levOK (g : Group) (x : NQ) : Row → Bool
  | .lev i => T7Windows.Kernel.plevOK (SQ.toNQ ((g.edge i).eval x))
  | _ => true

/-- The weighted cost of the rows at `x`. -/
def Cell.rowsCost (c : Cell) (g : Group) (x : NQ) : SQ :=
  c.rows.foldr (fun r t => SQ.add (SQ.mul (SQ.ofNQ r.2)
    (SQ.add (costAt (r.1.cost g c) x) (r.1.levCost g x))) t) (SQ.ofNat 0)

/-- The weighted coefficient of the rows on the bin `r`. -/
def Cell.rowsCoef (c : Cell) (K r : ℕ) : SQ :=
  c.rows.foldr (fun w t => SQ.add (SQ.mul (SQ.ofNQ w.2) (w.1.coef K r)) t) (SQ.ofNat 0)

/-! ## A group -/

/-- The exact values at a knot. -/
def Group.frameOK (g : Group) (fr : Cert8A.Frame) : Bool :=
  Nat.ble 1 fr.Q && Nat.beq (fr.Q % 2) 0 && NQ.le (NQ.ofNat fr.a) (NQ.nsmul fr.Q fr.x) &&
    NQ.le (NQ.nsmul fr.Q fr.x) (NQ.ofNat fr.a) &&
    Nat.beq fr.edges.length (g.K + 1) &&
    (List.range (g.K + 1)).all (fun r => SQ.le (SQ.ofNat (fr.edges.getD r 0))
      (SQ.nsmul fr.Q ((g.edge r).eval fr.x)) && SQ.le (SQ.nsmul fr.Q ((g.edge r).eval fr.x))
      (SQ.ofNat (fr.edges.getD r 0))) &&
    holesOK cutoff bench fr.x fr.Q g.holes fr.pieces

/-- One subcell between the knots `f₀` and `f₁`: the band and its strips. -/
def Group.subcellOK (g : Group) (f₀ f₁ : Cert8A.Frame) (sub : Cert8A.Subcell) : Bool :=
  Nat.beq (sub.cuts.headD (1, 1)).1 0 && Nat.beq (sub.cuts.headD (1, 1)).2 0 &&
    Nat.beq (sub.cuts.getLastD (0, 0)).1 f₀.a && Nat.beq (sub.cuts.getLastD (0, 0)).2 f₁.a &&
    stripsOK g.K rays g.configs f₀ f₁ (holeEnds f₀) (holeEnds f₁) sub.cuts sub.cfgs

/-- Every subcell between consecutive knots. -/
def Group.subcellsOK (g : Group) : List Cert8A.Frame → List Cert8A.Subcell → Bool
  | f₀ :: f₁ :: fs, sub :: subs => g.subcellOK f₀ f₁ sub && g.subcellsOK (f₁ :: fs) subs
  | [_], [] => true
  | _, _ => false

/-- A group passes: the edges run from the cutoff down to the scale, the knots run from `lo`
to `hi`, every knot is exact, the configurations lie below the origin level, and the strips
of every subcell hold. -/
def Group.ok (g : Group) : Bool :=
  NQ.lt (NQ.ofNat 0) g.lo && NQ.lt g.lo g.hi && Nat.ble 2 g.edges.length &&
    affEq (g.edge 0) (Aff.const (SQ.ofNQ cutoff)) &&
    affEq (g.edge g.K) (Aff.scale (SQ.ofNat 1)) &&
    NQ.le (g.frames.headD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x g.lo &&
    NQ.le g.lo (g.frames.headD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x &&
    NQ.le (g.frames.getLastD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x g.hi &&
    NQ.le g.hi (g.frames.getLastD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x &&
    (g.frames.zip g.frames.tail).all (fun ff => NQ.lt ff.1.x ff.2.x) &&
    (List.range g.K).all (fun r => g.affLe (g.edge (r + 1)) (g.edge r)) &&
    g.frames.all g.frameOK &&
    g.configs.all (fun cfg => Nat.beq cfg.length 2 &&
      cfg.all fun rc => Nat.blt rc.top level) &&
    g.subcellsOK g.frames g.subcells

/-! ## A cell -/

/-- The best weighted value of a top segment of either ray. -/
def configValue (w : List Signed) (cfg : List Cert8A.RayCfg) : Signed :=
  smax (listMax (prefixValues w (0, 0) (cfg.getD 0 ⟨0, [], 0⟩).bins))
    (listMax (prefixValues w (0, 0) (cfg.getD 1 ⟨0, [], 0⟩).bins))

/-- The bound at one knot: the row costs plus the strip sum are at most `B`. -/
def Cell.boundOK (c : Cell) (g : Group) (fr : Cert8A.Frame) (cuts cfgs : List ℕ) : Bool :=
  c.rows.all (fun r => r.1.levOK g fr.x) &&
    SQ.le (SQ.add (c.rowsCost g fr.x)
      (SQ.ofNQ (NQ.ofFrac (phaseSum c.values cuts cfgs) (c.wden * fr.Q)))) (SQ.ofNQ bench)

/-- The bounds at both knots of every subcell. -/
def Cell.boundsOK (c : Cell) (g : Group) : List Cert8A.Frame → List Cert8A.Subcell → Bool
  | f₀ :: f₁ :: fs, sub :: subs =>
      c.boundOK g f₀ (sub.cuts.map Prod.fst) sub.cfgs &&
        c.boundOK g f₁ (sub.cuts.map Prod.snd) sub.cfgs && c.boundsOK g (f₁ :: fs) subs
  | _, _ => true

/-- A cell passes against its group: its rows and their gates, the residual identity of the
weights, the values of the configurations and the bounds at the knots. -/
def Cell.ok (g : Group) (c : Cell) : Bool :=
  c.rows.all (fun r => r.1.ok g c) &&
    Nat.ble 1 c.wden && Nat.beq c.weights.length g.K &&
    (List.range g.K).all (fun r =>
      let lam := SQ.sub (SQ.ofNat 1) (c.rowsCoef g.K r)
      let w := c.weights.getD r (0, 0)
      SQ.le (SQ.nsmul c.wden lam) (SQ.nsmul 2 (SQ.sub (SQ.ofNat w.1) (SQ.ofNat w.2))) &&
        SQ.le (SQ.nsmul 2 (SQ.sub (SQ.ofNat w.1) (SQ.ofNat w.2))) (SQ.nsmul c.wden lam)) &&
    Nat.beq c.values.length g.configs.length &&
    (g.configs.zip c.values).all (fun cv =>
      Nat.ble (configValue c.weights cv.1).1 (cv.2 + (configValue c.weights cv.1).2)) &&
    c.boundsOK g g.frames g.subcells

end Erdos361.Certificates.T7Phase
