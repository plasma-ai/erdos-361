module

public import Erdos361.Certificates.Cert8A.Checker

/-! # Signed-phase cell checker for row 24

A cell bounds the prefix mass `P(s)` by `ρ(s) = (5s - 1)/11` on a convex polygon of the least
scale `a` and the cutoff `s`. Its bin edges `E 0 = s > ⋯ > E K = a` are affine forms in `(a, s)`.
Its weighted rows are pair caps at the least scale, growth and reflect rows and repeated-slot
triples. The residual weights of the bins are spread over the two conflicting rays
`1/2 + u + j a` and `1/2 - u + j a` of the phase band `[0, a]`. The family-2 holes and their
pullbacks stop the rays.

A form `(c + x a + y s)/88` holds integers, and a corner `(A/Q, S/Q)` natural numbers, so the
value of a form at a corner, times `88 Q`, is an integer. The cell is cut into trapezoids
`{s₀ ≤ s ≤ s₁}` between two lines; on each the phase cuts keep their order, and every strip of
the phase band has a configuration: the top level, bins and stop of each ray. Every check is an
inequality between affine functions of `(a, s)` and the bound is convex, so the checks at the
four corners of a trapezoid hold on all of it.

A window `(i, i', m)` of the period `k a` holds the bins from the edge `i` to the edge `i'`: in
mode `0` its bottom `E i - k a` is the edge `i'`; in mode `1` the edge `i'` is `a` and the bottom
lies at or below `a`; in mode `2` (pair rows only) `i = 0` and its top is `E i' + a ≥ s`. -/

@[expose] public section

namespace Erdos361.Certificates.Row24Phase

open Cert8A (ind)

/-! ## Forms and corners -/

/-- An affine form `(c + x a + y s) / 88` of the least scale `a` and the cutoff `s`. -/
structure Form where
  /-- The constant term, times `88`. -/
  c : ℤ
  /-- The coefficient of the scale, times `88`. -/
  x : ℤ
  /-- The coefficient of the cutoff, times `88`. -/
  y : ℤ

namespace Form

/-- The zero form. -/
def zero : Form := ⟨0, 0, 0⟩

/-- The sum of two forms. -/
def add (f g : Form) : Form := ⟨f.c + g.c, f.x + g.x, f.y + g.y⟩

/-- The difference of two forms. -/
def sub (f g : Form) : Form := ⟨f.c - g.c, f.x - g.x, f.y - g.y⟩

/-- An integer multiple of a form. -/
def smul (k : ℤ) (f : Form) : Form := ⟨k * f.c, k * f.x, k * f.y⟩

/-- The constant `n / 88`. -/
def const (n : ℤ) : Form := ⟨n, 0, 0⟩

/-- The multiple `n a / 88` of the scale. -/
def scale (n : ℤ) : Form := ⟨0, n, 0⟩

/-- Equal forms. -/
def beq (f g : Form) : Bool := decide (f.c = g.c) && decide (f.x = g.x) && decide (f.y = g.y)

end Form

/-- A corner `(A / Q, S / Q)`: the scale `a = A / Q` and the cutoff `s = S / Q`. -/
structure Corner where
  /-- The scale times `Q`. -/
  A : ℕ
  /-- The cutoff times `Q`. -/
  S : ℕ
  /-- The denominator. -/
  Q : ℕ

/-- The value of a form at a corner, times `88 Q`. -/
def Form.eval (f : Form) (p : Corner) : ℤ := f.c * (p.Q : ℤ) + f.x * (p.A : ℤ) + f.y * (p.S : ℤ)

/-! ## Cells -/

/-- A row of the weighted dual over the bins `(E (r + 1), E r]` for `r < K`. -/
inductive Row where
  /-- The pair cap at the least scale on two windows of the period `a`. -/
  | pair (w v : ℕ × ℕ × ℕ)
  /-- The growth row: `h` times the bins `[i, j)` less the bins `[g, l)`, shifted by `p x`. -/
  | growth (i j h p g l : ℕ)
  /-- The reflect row: `h` times the bins `[i, j)` plus the bins `[g, l)`, shifted by `p x`. -/
  | reflect (i j h p g l : ℕ)
  /-- The repeated-slot triple at the period `k x`: `j` copies of the window `w` and `3 - j` of `v`,
  with the hole count `W = k a` or, if `tail`, `W = t - a`. -/
  | g31 (k j : ℕ) (w v : ℕ × ℕ × ℕ) (tail : Bool)

/-- A family-2 hole at `K`, with the prefix cutoff `s`,
`(1 + (2K - 1) a)/4` or `(K + 1) a` by `branch`, pulled back by `z ↦ h z + j a`. -/
structure Hole where
  /-- The index `K`. -/
  K : ℕ
  /-- The branch of the prefix cutoff. -/
  branch : ℕ
  /-- The multiplier of the pullback. -/
  h : ℕ
  /-- The shift of the pullback, in copies of the least scale. -/
  j : ℕ

/-- The positions of one ray on a strip: the level of its top position in the host, the bins
of the listed positions, and `0` for a list ending below the host or `f + 1` for one ending in
the hole `f`. -/
structure RayCfg where
  /-- The level of the top position. -/
  top : ℤ
  /-- The bins of the listed positions, from the top. -/
  bins : List ℕ
  /-- How the list ends. -/
  stop : ℕ

/-- A trapezoid of a cell: the bottom `s = Y₀/Q₀` with `a` from `L₀/Q₀` to `R₀/Q₀`, the top
`s = Y₁/Q₁` with `a` from `L₁/Q₁` to `R₁/Q₁`, the indices of its phase cuts and the
configuration index of every strip. -/
structure Piece where
  /-- The denominator of the bottom. -/
  Q₀ : ℕ
  /-- The bottom cutoff, times `Q₀`. -/
  Y₀ : ℕ
  /-- The bottom left scale, times `Q₀`. -/
  L₀ : ℕ
  /-- The bottom right scale, times `Q₀`. -/
  R₀ : ℕ
  /-- The denominator of the top. -/
  Q₁ : ℕ
  /-- The top cutoff, times `Q₁`. -/
  Y₁ : ℕ
  /-- The top left scale, times `Q₁`. -/
  L₁ : ℕ
  /-- The top right scale, times `Q₁`. -/
  R₁ : ℕ
  /-- The cuts of the phase band, as indices of the cell's cut forms. -/
  cuts : List ℕ
  /-- The configuration of each strip. -/
  cfgs : List ℕ

/-- A signed-phase cell. -/
structure Cell where
  /-- The bin edges, from `s` down to `a`. -/
  edges : List Form
  /-- The rows and their multipliers, as numerators over `wden`. -/
  rows : List (Row × ℕ)
  /-- The denominator of the multipliers. -/
  wden : ℕ
  /-- The residual weight of every bin, times `wden`. -/
  weights : List ℤ
  /-- The holes. -/
  holes : List Hole
  /-- The phase cut forms. -/
  cuts : List Form
  /-- The configurations of the two rays on a strip. -/
  configs : List (RayCfg × RayCfg)
  /-- The claimed value of each configuration, times `wden`. -/
  values : List ℕ

/-- The number of bins. -/
def Cell.K (c : Cell) : ℕ := c.edges.length - 1

/-- The edge `i`. -/
def Cell.edge (c : Cell) (i : ℕ) : Form := c.edges.getD i Form.zero

/-- The top of a window: `E i`, or `E i' + a` in mode `2`. -/
def Cell.top (c : Cell) (w : ℕ × ℕ × ℕ) : Form :=
  cond (Nat.beq w.2.2 2) ((c.edge w.2.1).add (Form.scale 88)) (c.edge w.1)

/-! ## Rows -/

/-- A window of the period `k a`, checked once per cell. -/
def Cell.windowOK (c : Cell) (k : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt w.1 w.2.1 && Nat.ble w.2.1 c.K &&
    match w.2.2 with
    | 0 => Form.beq (c.edge w.2.1) ((c.edge w.1).sub (Form.scale (88 * k)))
    | 1 => Nat.beq w.2.1 c.K
    | 2 => Nat.beq w.1 0 && Nat.beq k 1
    | _ => false

/-- The indices of a row, checked once per cell. -/
def Row.ok (c : Cell) : Row → Bool
  | .pair w v => c.windowOK 1 w && c.windowOK 1 v
  | .growth i j h _ g l => Nat.ble i j && Nat.ble j c.K && Nat.ble g l && Nat.ble l c.K &&
      Nat.ble 1 h
  | .reflect i j h _ g l => Nat.ble i j && Nat.ble j c.K && Nat.ble g l && Nat.ble l c.K &&
      Nat.ble 1 h
  | .g31 k j w v _ => Nat.ble 1 k && (Nat.beq j 1 || Nat.beq j 2) && Nat.ble w.2.2 1 &&
      Nat.ble v.2.2 1 && c.windowOK k w && c.windowOK k v

/-- The coefficient of a row on the bin `r`. -/
def Row.coef : Row → ℕ → ℤ
  | .pair w v, r => (ind w.1 w.2.1 r : ℤ) + ind v.1 v.2.1 r
  | .growth i j h _ g l, r => (h : ℤ) * ind i j r - ind g l r
  | .reflect i j h _ g l, r => (h : ℤ) * ind i j r + ind g l r
  | .g31 _ j w v _, r => (j : ℤ) * ind w.1 w.2.1 r + ((3 - j : ℕ) : ℤ) * ind v.1 v.2.1 r

/-- The positive part `(1 - 2j) Y + j W + j (t - H)` of a repeated-slot triple cost, with
`Y = k a`, the top `t` of `w`, `W = Y` or `t - a`, and `H = 1 - j t - (3 - j) T + 2 Y` for
the top `T` of `v`. -/
def Row.g31Part (c : Cell) (k j : ℕ) (w v : ℕ × ℕ × ℕ) (tail : Bool) : Form :=
  let t := c.edge w.1
  let Y := Form.scale (88 * k)
  let W := cond tail (t.sub (Form.scale 88)) Y
  let H := (((Form.const 88).sub (t.smul j)).sub ((c.edge v.1).smul (3 - j : ℕ))).add
    (Y.smul 2)
  ((Y.smul (1 - 2 * (j : ℤ))).add (W.smul j)).add ((t.sub H).smul j)

/-- The cost of a row, times `48`: a base form and positive parts with natural coefficients,
so that the cost is `(base + ∑ k (part)₊) / 48`. -/
def Row.cost (c : Cell) : Row → Form × List (ℕ × Form)
  | .pair w v => (Form.scale 2112,
      [(48, ((c.top w).add (c.top v)).sub ⟨44, 44, 0⟩)])
  | .growth i j h p g l => (Form.zero,
      [(48, (((c.edge i).smul h).add (Form.scale (88 * p))).sub (c.edge g)),
       (48, (c.edge l).sub (((c.edge j).smul h).add (Form.scale (88 * p))))])
  | .reflect i j h p g l => (((c.edge i).sub (c.edge j)).smul (48 * h),
      [(48, ((Form.const 88).sub (((c.edge i).smul h).add (Form.scale (88 * p)))).sub
          (c.edge l)),
       (48, (((c.edge g).sub (Form.const 88)).add ((c.edge j).smul h)).add
          (Form.scale (88 * p)))])
  | .g31 k j w v tail => ((Form.scale (88 * k)).smul 48,
      [(cond (Nat.beq j 1) 3 2, Row.g31Part c k j w v tail)])

/-- The value at a corner of a cost, times `88 Q`. -/
def costAt (cost : Form × List (ℕ × Form)) (p : Corner) : ℤ :=
  cost.2.foldr (fun q t => (q.1 : ℤ) * max 0 (q.2.eval p) + t) (cost.1.eval p)

/-- The weighted cost of the rows at a corner, times `48 · 88 Q · wden`. -/
def Cell.rowsCost (c : Cell) (p : Corner) : ℤ :=
  c.rows.foldr (fun r t => (r.2 : ℤ) * costAt (r.1.cost c) p + t) 0

/-- The weighted coefficient of the rows on the bin `r`, times `wden`. -/
def Cell.rowsCoef (c : Cell) (r : ℕ) : ℤ :=
  c.rows.foldr (fun w t => (w.2 : ℤ) * w.1.coef r + t) 0

/-- The gates of a window at a corner, with the edge values `E` and the scale `α`. -/
def windowGate (E : List ℤ) (α : ℤ) (k : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  match w.2.2 with
  | 1 => decide (E.getD w.1 0 ≤ ((k : ℤ) + 1) * α)
  | 2 => decide (E.getD 0 0 ≤ E.getD w.2.1 0 + α)
  | _ => true

/-- The gates of a row at a corner, with the edge values `E`, the unit `one` and the scale
`α`. -/
def Row.gates (E : List ℤ) (one α : ℤ) : Row → Bool
  | .pair w v => windowGate E α 1 w && windowGate E α 1 v
  | .g31 k j w v _ => windowGate E α k w && windowGate E α k v &&
      decide ((j : ℤ) * E.getD w.1 0 + ((3 - j : ℕ) : ℤ) * E.getD v.1 0 ≤ one + k * α) &&
      (Nat.beq j 1 || decide (2 * E.getD v.1 0 ≤ one + k * α))
  | _ => true

/-! ## Holes -/

/-- The prefix cutoff of a hole at a corner, times `88 Q`. -/
def Hole.cutoff (hl : Hole) (p : Corner) : ℤ :=
  match hl.branch with
  | 0 => 88 * (p.S : ℤ)
  | 1 => 22 * (p.Q : ℤ) + 22 * (2 * (hl.K : ℤ) - 1) * p.A
  | _ => 88 * ((hl.K : ℤ) + 1) * p.A

/-- The family gates of a hole at a corner. -/
def Hole.gatesAt (hl : Hole) (p : Corner) : Bool :=
  let T := hl.cutoff p
  decide (0 ≤ T) && decide (T ≤ 88 * (p.S : ℤ)) && decide (2 * T ≤ 88 * (p.Q : ℤ) + 88 * p.A) &&
    decide (T ≤ 88 * ((hl.K : ℤ) + 1) * p.A) &&
    decide (4 * T ≤ 88 * (p.Q : ℤ) + 88 * (2 * (hl.K : ℤ) - 1) * p.A)

/-- The pulled-back hole at a corner: the multiplier `h` and the ends `h L` and `h U`, times
`88 Q`, where `L = 1 - 2T - 2δ` and `U = 1 - 2s + 2δ` with `δ = ρ - K a/4`, less `j a`. -/
def Hole.ends (hl : Hole) (p : Corner) : ℤ × ℤ × ℤ :=
  let d : ℤ := 40 * p.S - 8 * p.Q - 22 * hl.K * p.A
  (hl.h, 88 * p.Q - 2 * hl.cutoff p - 2 * d - 88 * hl.j * p.A,
    88 * p.Q - 176 * p.S + 2 * d - 88 * hl.j * p.A)

/-! ## Strips -/

/-- The edge values `e₀, e₁` at the head of a list. -/
def headPair : List ℤ → Option (ℤ × ℤ)
  | e₀ :: e₁ :: _ => some (e₀, e₁)
  | _ => none

/-- The listed positions of a ray lie in their bins: the position of level `t` runs from
`lo + t α` to `hi + t α` over the strip. The bins do not decrease, and `L` is the list of edge
values from the previous bin `b` on. -/
def binsOK (α lo hi : ℤ) : ℤ → ℕ → List ℤ → List ℕ → Bool
  | _, _, _, [] => true
  | t, b, L, b' :: bs => Nat.ble b b' &&
      match headPair (L.drop (b' - b)) with
      | some e => decide (e.2 ≤ lo + t * α) && decide (hi + t * α ≤ e.1) &&
          binsOK α lo hi (t - 1) b' (L.drop (b' - b)) bs
      | none => false

/-- The positions of one ray on a strip at a corner. The last edge is the scale `α`. -/
def rayOK (E : List ℤ) (H : List (ℤ × ℤ × ℤ)) (α lo hi : ℤ) (rc : RayCfg) : Bool :=
  decide (E.getD 0 0 ≤ lo + (rc.top + 1) * α) && binsOK α lo hi rc.top 0 E rc.bins &&
    match rc.stop with
    | 0 => decide (hi + (rc.top - rc.bins.length) * α ≤ α)
    | f + 1 => Nat.blt f H.length &&
        decide ((H.getD f (1, 0, 0)).2.1 ≤
          (H.getD f (1, 0, 0)).1 * (lo + (rc.top - rc.bins.length) * α)) &&
        decide ((H.getD f (1, 0, 0)).1 * (hi + (rc.top - rc.bins.length) * α) ≤
          (H.getD f (1, 0, 0)).2.2)

/-- The default configuration. -/
def noCfg : RayCfg × RayCfg := (⟨0, [], 0⟩, ⟨0, [], 0⟩)

/-- Every strip at a corner: consecutive cut values `u ≤ v`, and the positions of the plus ray
from `1/2 + u` to `1/2 + v` and of the minus ray from `1/2 - v` to `1/2 - u`. -/
def Cell.stripsOK (c : Cell) (E : List ℤ) (H : List (ℤ × ℤ × ℤ)) (α half : ℤ) :
    List ℤ → List ℕ → Bool
  | u :: v :: cs, i :: is => decide (u ≤ v) && Nat.blt i c.configs.length &&
      rayOK E H α (half + u) (half + v) (c.configs.getD i noCfg).1 &&
      rayOK E H α (half - v) (half - u) (c.configs.getD i noCfg).2 &&
      c.stripsOK E H α half (v :: cs) is
  | [_], [] => true
  | _, _ => false

/-- The strip sum `∑ V (v - u)` of the claimed values over the cut values. -/
def phaseSum (values : List ℕ) : List ℤ → List ℕ → ℤ
  | u :: v :: cs, i :: is => (values.getD i 0 : ℤ) * (v - u) + phaseSum values (v :: cs) is
  | _, _ => 0

/-- A list of values decreases weakly. -/
def decreasing : List ℤ → Bool
  | x :: y :: l => decide (y ≤ x) && decreasing (y :: l)
  | _ => true

/-! ## A trapezoid -/

/-- Every check at one corner: the edges decrease, the row and hole gates hold, the strips
hold, and the weighted row costs plus the strip sum are at most `ρ`. -/
def Cell.cornerOK (c : Cell) (pc : Piece) (p : Corner) : Bool :=
  let E := c.edges.map (·.eval p)
  let α : ℤ := 88 * p.A
  let C := pc.cuts.map fun i => (c.cuts.getD i Form.zero).eval p
  decreasing E && c.rows.all (fun r => r.1.gates E (88 * p.Q) α) &&
    c.holes.all (·.gatesAt p) &&
    c.stripsOK E (c.holes.map (·.ends p)) α (44 * p.Q) C pc.cfgs &&
    decide (2 * c.rowsCost p + 48 * phaseSum c.values C pc.cfgs ≤
      96 * c.wden * (40 * p.S - 8 * p.Q))

/-- The four corners of a trapezoid. -/
def Piece.corners (pc : Piece) : List Corner :=
  [⟨pc.L₀, pc.Y₀, pc.Q₀⟩, ⟨pc.R₀, pc.Y₀, pc.Q₀⟩, ⟨pc.L₁, pc.Y₁, pc.Q₁⟩, ⟨pc.R₁, pc.Y₁, pc.Q₁⟩]

/-- A trapezoid passes: its corners are ordered with positive scales, its cuts run from `0` to
`a`, and every corner passes. -/
def Cell.pieceOK (c : Cell) (pc : Piece) : Bool :=
  Nat.ble 1 pc.Q₀ && Nat.ble 1 pc.Q₁ && Nat.blt (pc.Y₀ * pc.Q₁) (pc.Y₁ * pc.Q₀) &&
    Nat.ble 1 pc.L₀ && Nat.ble 1 pc.L₁ && Nat.ble pc.L₀ pc.R₀ && Nat.ble pc.L₁ pc.R₁ &&
    Form.beq (c.cuts.getD (pc.cuts.headD 0) Form.zero) Form.zero &&
    Form.beq (c.cuts.getD (pc.cuts.getLastD 0) Form.zero) (Form.scale 88) &&
    pc.corners.all (c.cornerOK pc)

/-! ## A cell -/

/-- Every prefix sum of the weights of a ray's bins, from `t`, is at most `V`. -/
def prefixOK (w : List ℤ) (V : ℕ) : ℤ → List ℕ → Bool
  | _, [] => true
  | t, b :: bs => decide (t + w.getD b 0 ≤ V) && prefixOK w V (t + w.getD b 0) bs

/-- Everything of a cell but its trapezoids: the edges run from `s` to `a`, the rows and holes
are valid, the weights are the residual of the rows, the two rays conflict on every
configuration, and each claimed value bounds every top segment of either ray. -/
def Cell.headOK (c : Cell) : Bool :=
  Nat.ble 2 c.edges.length && Form.beq (c.edge 0) ⟨0, 0, 88⟩ &&
    Form.beq (c.edge c.K) ⟨0, 88, 0⟩ && c.rows.all (fun r => r.1.ok c) && Nat.ble 1 c.wden &&
    Nat.beq c.weights.length c.K &&
    (List.range c.K).all (fun r => decide (c.weights.getD r 0 = c.wden - c.rowsCoef r)) &&
    c.holes.all (fun hl => Nat.ble 1 hl.K && Nat.ble hl.branch 2 && Nat.ble 1 hl.h) &&
    c.configs.all (fun cfg => decide (cfg.1.top + cfg.2.top ≤ 0)) &&
    Nat.beq c.values.length c.configs.length &&
    (c.configs.zip c.values).all (fun cv =>
      prefixOK c.weights cv.2 0 cv.1.1.bins && prefixOK c.weights cv.2 0 cv.1.2.bins)

end Erdos361.Certificates.Row24Phase
