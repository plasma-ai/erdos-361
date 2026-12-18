module

public import Erdos361.Certificates.T6HighShell.Eliminate
public import Mathlib.Data.Fin.VecNotation

/-! # Reflected receiver holes at the two high donor seams

In the third high strip `[1223/23100, S/5]` a positive donor prefix has step `d`
and Lev parameter one, and two consecutive compatible arities `h` and `h + d`
enclose the target. Write `a` for the minimum scale, `Δ = b - a - d p` for the
excess of the donor span over packing, and `w = a + d p`.

A node of the box tree is a scale interval `[l, u]` and a span interval `[D₀, D₁]`.
Its box tightens the span interval by the donor constraints and bounds `w` below
by `K`. A Lev leaf has infeasible affine donor constraints; an empty leaf has an
empty tightened span interval; a physical leaf carries one certificate for each
residue `g` of the least element modulo `d`.

A certificate partitions strips into pieces. A piece counts the residues it lists
and forbids the others. A forbidden residue on a piece has a translate count and a
chain of reflected donor intervals: their union contains the translated piece for
every scale in the box. The strips are either `[l, S]` (direct) or the five last
windows, in coordinates `y = S - (i + 1) a + r` for `r` in `[start, u]`. -/

@[expose] public section

namespace Erdos361.Certificates.T6HighDonor

open T6HighShell

/-- The anchor cutoff `S`. -/
def anchor : ℚ := 921 / 3080

/-- The benchmark `B`. -/
def benchmark : ℚ := 3 / 56

/-- A donor arity, and the number of copies of a receiver point that complement it. -/
structure Reflection where
  /-- The donor arity, at least two. -/
  arity : ℕ
  /-- The number of copies of the receiver point, at least one. -/
  copies : ℕ

/-- A forbidden residue on a piece. -/
structure Hole where
  /-- The residue modulo the donor step. -/
  residue : ℕ
  /-- The number of copies of the least element added before reflecting. -/
  shift : ℕ
  /-- Strictly overlapping reflected donor intervals whose union holds the piece. -/
  chain : List Reflection

/-- A piece of a strip, from the previous endpoint to `hi`. -/
structure Piece where
  /-- The right endpoint. -/
  hi : ℚ
  /-- The residues counted on this piece. -/
  allowed : List ℕ
  /-- The reasons for the residues not counted. -/
  holes : List Hole

/-- A strip partitioned into pieces. -/
structure Strip where
  /-- The left endpoint. -/
  start : ℚ
  /-- The pieces, in increasing order. -/
  pieces : List Piece

/-- The certificate of a physical leaf for one residue of the least element. -/
inductive Mode where
  /-- Partition `[l, S]` in absolute coordinates. -/
  | direct (s : Strip)
  /-- Partition the five last windows and combine them by the doubled gates. -/
  | windows (s₀ s₁ s₂ s₃ s₄ : Strip)

/-- A node of the box tree. -/
inductive Node where
  /-- The affine donor constraints are infeasible on the scale interval. -/
  | lev
  /-- The tightened span interval is empty. -/
  | empty
  /-- One certificate for each residue of the least element. -/
  | leaf (modes : List Mode)
  /-- Bisect the scale interval. -/
  | splitScale (left right : Node)
  /-- Bisect the tightened span interval. -/
  | splitSpan (left right : Node)

/-- The scale interval of a node, a lower bound for `w`, and the tightened span interval. -/
structure Box where
  /-- The least scale. -/
  l : ℚ
  /-- The greatest scale. -/
  u : ℚ
  /-- A lower bound for `w`. -/
  K : ℚ
  /-- The least span excess. -/
  lower : ℚ
  /-- The greatest span excess. -/
  upper : ℚ

/-- The box of a node: `K` from the donor mass floor, and the span interval tightened
by packing, the cutoff, and the two seam inequalities. -/
def bounds (d h : ℕ) (l u D₀ D₁ : ℚ) : Box :=
  let slope : ℚ := 1 - 7 * d / 8
  let K := d * benchmark + slope * (if 0 < slope then l else u)
  ⟨l, u, K, max D₀ (max 0 ((1 - (h + d) * u) / 2)),
    min D₁ (min (anchor - 4 * l - K) ((1 - h * K) / (h - 2)))⟩

/-- The donor constraints on the variables `(Δ, a, w)` over the scale interval `[l, u]`. -/
def levRows (d h : ℕ) (l u : ℚ) : List (Bound 3) :=
  [⟨![0, 1, 0], u⟩, ⟨![0, -1, 0], -l⟩, ⟨![-1, 0, 0], 0⟩, ⟨![1, 4, 1], anchor⟩,
    ⟨![0, 1 - 7 * d / 8, -1], -(d * benchmark)⟩, ⟨![(h : ℚ) - 2, 0, h], 1⟩,
    ⟨![-2, -((h : ℚ) + d), 0], -1⟩, ⟨![1, 1, -1], 0⟩, ⟨![0, 1, -1], 0⟩]

/-- The reflected donor interval: a receiver point inside it would complement the
filled donor block of this arity. -/
def Reflection.lo (b : Box) (r : Reflection) : ℚ :=
  (1 - (r.arity * b.K + ((r.arity : ℚ) - 2) * b.lower)) / r.copies

/-- The right endpoint of the reflected donor interval. -/
def Reflection.hi (b : Box) (r : Reflection) : ℚ :=
  (1 - (r.arity * b.u + 2 * b.upper)) / r.copies

/-- The arity and copies are admissible, and the receiver residue makes the word
compatible with the target. -/
def Reflection.ok (d g residue : ℕ) (r : Reflection) : Bool :=
  Nat.ble 2 r.arity && Nat.ble 1 r.copies && Nat.beq ((r.arity * g + r.copies * residue) % d) 0

/-- A chain of strictly overlapping reflected intervals covers `[start, finish]`. -/
def chainOK (d g residue : ℕ) (b : Box) : ℚ → ℚ → List Reflection → Bool
  | _, _, [] => false
  | start, finish, [r] => r.ok d g residue && decide (r.lo b ≤ start) && decide (finish ≤ r.hi b)
  | start, finish, r :: s :: rs => r.ok d g residue && decide (r.lo b ≤ start) &&
      decide (s.lo b < r.hi b) && chainOK d g residue b (s.lo b) finish (s :: rs)

/-- The point `base + coeff * a + x`. -/
def place (base : ℚ) (coeff : ℤ) (a x : ℚ) : ℚ := base + coeff * a + x

/-- A piece of a strip in the frame `base + coeff * a`, from `lo`, is well formed:
every residue is counted or forbidden by a chain at both ends of the scale interval. -/
def pieceOK (d g : ℕ) (b : Box) (base : ℚ) (coeff : ℤ) (lo : ℚ) (p : Piece) : Bool :=
  decide (lo ≤ p.hi) &&
    (List.range d).all (fun v => p.allowed.contains v || p.holes.any fun e => e.residue == v) &&
    p.holes.all fun e =>
      Nat.blt e.residue d &&
        chainOK d g ((e.residue + e.shift * g) % d) b
          (min (place base (coeff + e.shift) b.l lo) (place base (coeff + e.shift) b.u lo))
          (max (place base (coeff + e.shift) b.l p.hi) (place base (coeff + e.shift) b.u p.hi))
          e.chain

/-- The pieces form a chain from `lo` to `finish`. -/
def stripOK (d g : ℕ) (b : Box) (base : ℚ) (coeff : ℤ) : ℚ → ℚ → List Piece → Bool
  | lo, finish, [] => decide (lo = finish)
  | lo, finish, p :: ps => pieceOK d g b base coeff lo p && stripOK d g b base coeff p.hi finish ps

/-- The counted mass of the pieces from `lo`: each piece counts its residues with density `1/d`. -/
def stripMass (d : ℕ) : ℚ → List Piece → ℚ
  | _, [] => 0
  | lo, p :: ps => p.allowed.length * (p.hi - lo) / d + stripMass d p.hi ps

/-- The `i`-th last window, from `start` to `u` in the coordinates `S - (i + 1) a + r`. -/
def windowOK (d g : ℕ) (b : Box) (i : ℕ) (s : Strip) : Bool :=
  (decide (s.start = 0) || decide (s.start ≤ (i + 2) * b.l - anchor)) &&
    stripOK d g b anchor (-((i : ℤ) + 1)) s.start b.u s.pieces

/-- The doubled gates combine the five window masses. -/
def windowCap (u z₀ z₁ z₂ z₃ z₄ : ℚ) : ℚ :=
  let v := min (u / 4) z₁
  min (u / 2) (z₀ + z₂) + min (v + z₃) (u / 4 + v / 2) + z₄

/-- The certificate of a physical leaf for the residue `g` bounds the anchor mass below `B`. -/
def modeOK (d g : ℕ) (b : Box) : Mode → Bool
  | .direct s => decide (s.start = b.l) && stripOK d g b 0 0 s.start anchor s.pieces &&
      decide (stripMass d s.start s.pieces < benchmark)
  | .windows s₀ s₁ s₂ s₃ s₄ => windowOK d g b 0 s₀ && windowOK d g b 1 s₁ &&
      windowOK d g b 2 s₂ && windowOK d g b 3 s₃ && windowOK d g b 4 s₄ &&
      decide (anchor ≤ 6 * b.l) &&
      decide (windowCap b.u (stripMass d s₀.start s₀.pieces) (stripMass d s₁.start s₁.pieces)
        (stripMass d s₂.start s₂.pieces) (stripMass d s₃.start s₃.pieces)
        (stripMass d s₄.start s₄.pieces) < benchmark)

/-- The default certificate, which never passes. -/
def Mode.none : Mode := .direct ⟨0, []⟩

/-- The box tree check from the scale interval `[l, u]` and span interval `[D₀, D₁]`. -/
def check (d h : ℕ) : Node → ℚ → ℚ → ℚ → ℚ → Bool
  | .lev, l, u, _, _ => infeasible (levRows d h l u)
  | .empty, l, u, D₀, D₁ =>
      let b := bounds d h l u D₀ D₁
      decide (b.upper < b.lower)
  | .leaf ms, l, u, D₀, D₁ =>
      let b := bounds d h l u D₀ D₁
      (List.range d).all fun g => modeOK d g b (ms.getD g .none)
  | .splitScale t₁ t₂, l, u, D₀, D₁ =>
      let b := bounds d h l u D₀ D₁
      check d h t₁ l ((l + u) / 2) b.lower b.upper && check d h t₂ ((l + u) / 2) u b.lower b.upper
  | .splitSpan t₁ t₂, l, u, D₀, D₁ =>
      let b := bounds d h l u D₀ D₁
      check d h t₁ l u b.lower ((b.lower + b.upper) / 2) &&
        check d h t₂ l u ((b.lower + b.upper) / 2) b.upper

end Erdos361.Certificates.T6HighDonor
