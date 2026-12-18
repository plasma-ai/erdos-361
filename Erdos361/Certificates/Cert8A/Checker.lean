module

public import Erdos361.Certificates.Kernel

/-! # Phase-cell checker for Certificates 8.A and 8.B

A phase cell bounds the prefix mass at a cutoff `s` for every least scale `a`
in `[lo, hi]`. Its bins have the edges `hosts`, then `s - i a / M` for `i < k`, then `a`. A
cell holds weighted rows, the group weights of its residual, the forbidden holes, the phase
rays, and their positions on the phase strips of every subcell between consecutive knots.

Every value at a knot `x` is a natural number over the common denominator `Q` of that knot:
the scale `x Q`, the edges, the ends of the forbidden pieces and the phase cuts. The checker
compares the positions of every ray on every strip with the edges and holes at both ends of
the subcell, using natural numbers only. Ray levels are offset by `level`. The rows, families
and costs at the knots use the signed rationals `SQ`. A configuration of all rays on a strip
has a claimed value; its best choice of top segments, computed by eliminating rays into their
parents in the conflict forest, must not exceed it. -/

@[expose] public section

namespace Erdos361.Certificates.Cert8A

/-- The offset added to every ray level, so that the levels in a record are natural numbers. -/
def level : ℕ := 64

/-- The orders checked one by one in a rank rate; larger orders use the tail bound. -/
def rankOrders : ℕ := 200

/-- The cutoff `11/26`. -/
def cutoff : NQ := ⟨11, 25⟩

/-- The benchmark `37/364`. -/
def bench : NQ := ⟨37, 363⟩

/-- A row of the weighted dual over the physical bins `(e (i + 1), e i]` for `i < k`. -/
inductive Row where
  /-- The pair cap at the period `p x` on the windows from the edges `i` and `j`. -/
  | pair (p i j : ℕ)
  /-- The rank row at the period `p x` on the word of windows from the edges `slots`. -/
  | rank (p : ℕ) (rate : NQ) (slots : List ℕ)
  /-- The half-word rank row at the period `p x` on `4 m` copies of the window from `i`. -/
  | repeated (p i m : ℕ) (rate : NQ)
  /-- The growth row: `h` times the bins `[i, j)` less the bins `[g, l)`, shifted by `p x`. -/
  | growth (i j h p g l : ℕ)
  /-- The reflect row: `h` times the bins `[i, j)` plus the bins `[g, l)`, shifted by `p x`. -/
  | reflect (i j h p g l : ℕ)

/-- The family of a forbidden interval of scales, before its pullback. The family-3 ends
are affine `L₀ + L₁ a` and `U₀ + U₁ a` in the least scale `a`. -/
inductive Source where
  /-- Family 2 at `K`, with the prefix cutoff `s`, `(1 + (2K - 1) a) / 4` or `(K + 1) a`. -/
  | fam2 (K branch : ℕ)
  /-- Family 3 at `K` with the prefix cutoff `s`. -/
  | fam3s (K : ℕ) (L₀ L₁ U₀ U₁ : SQ)
  /-- Family 3 at `K` with the shell reflected in `n - j z - p x`. -/
  | fam3t (K j p : ℕ) (L₀ L₁ U₀ U₁ : SQ)

/-- A forbidden piece: a family interval pulled back by `z ↦ h z + j x`. -/
structure Piece where
  /-- The family. -/
  src : Source
  /-- The multiplier of the pullback. -/
  h : ℕ
  /-- The shift of the pullback, in copies of the least positive member. -/
  j : ℕ

/-- A phase ray with origin `num / den` and the group whose weights it carries. -/
structure Ray where
  /-- The numerator of the origin. -/
  num : ℕ
  /-- The denominator of the origin. -/
  den : ℕ
  /-- Whether the positions move up with the phase. -/
  plus : Bool
  /-- The weight group. -/
  group : ℕ

/-- The positions of one ray on a strip: the offset level of its top position in the host,
the bins of the listed positions, and `0` for a list ending below the host or `f + 1` for one
ending in the hole `f`. -/
structure RayCfg where
  /-- The top level plus `level`. -/
  top : ℕ
  /-- The bins of the listed positions, from the top. -/
  bins : List ℕ
  /-- How the list ends. -/
  stop : ℕ

/-- The exact values at a knot `x`, over the denominator `Q`. -/
structure Frame where
  /-- The knot. -/
  x : NQ
  /-- The common denominator. -/
  Q : ℕ
  /-- The knot times `Q`. -/
  a : ℕ
  /-- The bin edges times `Q`. -/
  edges : List ℕ
  /-- For every hole, the ends of its pieces times `Q`. -/
  pieces : List (List (ℕ × ℕ))

/-- The phase strips of a subcell: the cuts at its two knots, times their denominators, and
the configuration index of every strip. -/
structure Subcell where
  /-- The cuts at the left and right knots. -/
  cuts : List (ℕ × ℕ)
  /-- The configuration of each strip. -/
  cfgs : List ℕ

/-- A phase cell. -/
structure Cell where
  /-- The least scale. -/
  lo : NQ
  /-- The greatest scale. -/
  hi : NQ
  /-- The mesh. -/
  M : ℕ
  /-- The number of physical bins. -/
  k : ℕ
  /-- The host edges above the cutoff, from the top. -/
  hosts : List NQ
  /-- The phase rays. -/
  rays : List Ray
  /-- The witnessed conflicts `(plus ray, minus ray, d)`. -/
  conflicts : List (ℕ × ℕ × ℕ)
  /-- The elimination order `(ray, parent)` of the conflict forest. -/
  elim : List (ℕ × ℕ)
  /-- The rows and their multipliers. -/
  rows : List (Row × NQ)
  /-- The denominator of the ray weights. -/
  wden : ℕ
  /-- The ray weight of every group on every bin, times `wden`, as `pos - neg`. -/
  weights : List (List (ℕ × ℕ))
  /-- The holes, as chains of pieces. -/
  holes : List (List Piece)
  /-- The knots. -/
  frames : List Frame
  /-- The subcells between consecutive knots. -/
  subcells : List Subcell
  /-- The configurations of the rays on the strips. -/
  configs : List (List RayCfg)
  /-- The claimed value of each configuration, times `wden`. -/
  values : List ℕ

/-! ## Affine expressions -/

/-- An affine function `c₀ + c₁ a` of the least scale. -/
structure Aff where
  /-- The constant term. -/
  c₀ : SQ
  /-- The slope. -/
  c₁ : SQ

/-- An affine function `c₀ + c₁ ζ + c₂ a` of a member scale `ζ` and the least scale. -/
structure Aff2 where
  /-- The constant term. -/
  c₀ : SQ
  /-- The coefficient of `ζ`. -/
  c₁ : SQ
  /-- The coefficient of `a`. -/
  c₂ : SQ

namespace Aff

/-- The value at the scale `x`. -/
def eval (f : Aff) (x : NQ) : SQ := SQ.add f.c₀ (SQ.mul f.c₁ (SQ.ofNQ x))

/-- A constant. -/
def const (c : SQ) : Aff := ⟨c, SQ.ofNat 0⟩

/-- A multiple `c a` of the scale. -/
def scale (c : SQ) : Aff := ⟨SQ.ofNat 0, c⟩

/-- The sum. -/
def add (f g : Aff) : Aff := ⟨SQ.add f.c₀ g.c₀, SQ.add f.c₁ g.c₁⟩

/-- The difference. -/
def sub (f g : Aff) : Aff := ⟨SQ.sub f.c₀ g.c₀, SQ.sub f.c₁ g.c₁⟩

/-- The product with a constant. -/
def smul (c : SQ) (f : Aff) : Aff := ⟨SQ.mul c f.c₀, SQ.mul c f.c₁⟩

end Aff

/-- The value of `c₀ + c₁ ζ + c₂ a` at `ζ` and the scale `x`. -/
def Aff2.eval (f : Aff2) (ζ : SQ) (x : NQ) : SQ :=
  SQ.add (SQ.add f.c₀ (SQ.mul f.c₁ ζ)) (SQ.mul f.c₂ (SQ.ofNQ x))

/-- The rational `n / d` as a signed rational. -/
def frac (n d : ℕ) : SQ := SQ.ofNQ (NQ.ofFrac n d)

/-- `2 K - 1` as a signed rational. -/
def twoKm1 (K : ℕ) : SQ := SQ.sub (SQ.ofNat (2 * K)) (SQ.ofNat 1)

/-! ## Rows -/

/-- The edge `i` of the physical bins: `s - i a / M`, or `a` at `i = k`. -/
def edgeAff (s : NQ) (M k i : ℕ) : Aff :=
  cond (Nat.blt i k) ⟨SQ.ofNQ s, SQ.negate (frac i M)⟩ (Aff.scale (SQ.ofNat 1))

/-- The indicator of `lo ≤ r < hi`. -/
def ind (lo hi r : ℕ) : ℕ := cond (Nat.ble lo r && Nat.blt r hi) 1 0

/-- The coefficient of a row on the physical bin `r`. -/
def Row.coef (M : ℕ) : Row → ℕ → SQ
  | .pair p i j, r => SQ.ofNat (ind i (i + p * M) r + ind j (j + p * M) r)
  | .rank p _ slots, r => SQ.ofNat (slots.foldr (fun i t => ind i (i + p * M) r + t) 0)
  | .repeated p i m _, r => SQ.ofNat (4 * m * ind i (i + p * M) r)
  | .growth i j h _ g l, r => SQ.sub (SQ.ofNat (h * ind i j r)) (SQ.ofNat (ind g l r))
  | .reflect i j h _ g l, r => SQ.ofNat (h * ind i j r + ind g l r)

/-- The half-word rank cap `2 + (e - 2 - f) / h`. -/
def halfCap (e h f : ℕ) : ℕ := 2 + (e - 2 - f) / h

/-- The plain rank rate covers every order missing the divisor `D`. -/
def rankRateOK (D h : ℕ) (rate : NQ) : Bool :=
  NQ.le (NQ.add (NQ.ofNat 1) (NQ.ofFrac (h - 2) (rankOrders + 1))) rate &&
    (List.range rankOrders).all fun e => Nat.beq (D % (e + 1)) 0 ||
      NQ.le (NQ.ofNat (e + 1 + h - 2)) (NQ.nsmul (e + 1) rate)

/-- The half-word rate covers every order missing the even divisor `D`. -/
def repeatRateOK (D m : ℕ) (rate : NQ) : Bool :=
  NQ.le (NQ.add (NQ.ofNat 1) (NQ.ofFrac (4 * m - 2) (rankOrders + 1))) rate &&
    (List.range rankOrders).all fun e => Nat.beq (D % (e + 1)) 0 ||
      NQ.le (NQ.ofNat (4 * m * (halfCap (e + 1) (2 * m) (cond (Nat.beq ((e + 1) % 2) 1) 1 2) / 2)))
        (NQ.nsmul (e + 1) rate)

/-- The index ranges and rates of a row. -/
def Row.ok (D k : ℕ) : Row → Bool
  | .pair p i j => Nat.ble 1 p && Nat.blt i k && Nat.blt j k
  | .rank p rate slots => Nat.ble 1 p && Nat.ble 1 slots.length &&
      slots.all (fun i => Nat.blt i k) && rankRateOK D slots.length rate
  | .repeated p i m rate => Nat.ble 1 p && Nat.blt i k && Nat.ble 1 m && Nat.beq (D % 2) 0 &&
      repeatRateOK D m rate
  | .growth i j h _ g l => Nat.blt i j && Nat.ble j k && Nat.blt g l && Nat.ble l k &&
      Nat.ble 1 h
  | .reflect i j h _ g l => Nat.blt i j && Nat.ble j k && Nat.blt g l && Nat.ble l k &&
      Nat.ble 1 h

/-- The cost of a row: an affine part plus the positive parts of affine terms. -/
def Row.cost (s : NQ) (M k : ℕ) : Row → Aff × List Aff
  | .pair p i j => (Aff.scale (frac p 2), [Aff.sub (Aff.add (edgeAff s M k i) (edgeAff s M k j))
      ⟨frac 1 2, frac p 2⟩])
  | .rank p rate slots => (Aff.scale (SQ.ofNQ (NQ.nsmul p rate)),
      [Aff.sub (slots.foldr (fun i t => Aff.add (edgeAff s M k i) t) (Aff.const (SQ.ofNat 0)))
        ⟨SQ.ofNat 1, SQ.ofNat p⟩])
  | .repeated p _ _ rate => (Aff.scale (SQ.ofNQ (NQ.nsmul p rate)), [])
  | .growth i j h p g l =>
      (Aff.const (SQ.ofNat 0),
        [Aff.sub (Aff.add (Aff.smul (SQ.ofNat h) (edgeAff s M k i)) (Aff.scale (SQ.ofNat p)))
          (edgeAff s M k g),
         Aff.sub (edgeAff s M k l)
          (Aff.add (Aff.smul (SQ.ofNat h) (edgeAff s M k j)) (Aff.scale (SQ.ofNat p)))])
  | .reflect i j h p g l =>
      (Aff.sub (Aff.smul (SQ.ofNat h) (edgeAff s M k i)) (Aff.smul (SQ.ofNat h) (edgeAff s M k j)),
        [Aff.sub (Aff.sub (Aff.const (SQ.ofNat 1))
          (Aff.add (Aff.smul (SQ.ofNat h) (edgeAff s M k i)) (Aff.scale (SQ.ofNat p))))
          (edgeAff s M k l),
         Aff.add (Aff.sub (edgeAff s M k g) (Aff.const (SQ.ofNat 1)))
          (Aff.add (Aff.smul (SQ.ofNat h) (edgeAff s M k j)) (Aff.scale (SQ.ofNat p)))])

/-- The value of a cost at the scale `x`. -/
def costAt (c : Aff × List Aff) (x : NQ) : SQ :=
  c.2.foldr (fun f t => SQ.add (SQ.max0 (f.eval x)) t) (c.1.eval x)

/-- The scale gates of a row, as affine functions that must be nonnegative: the repeated
window fits the budget `4 m e ≤ 1 + p a`. -/
def Row.gates (s : NQ) (M k : ℕ) : Row → List Aff
  | .repeated p i m _ => [Aff.sub ⟨SQ.ofNat 1, SQ.ofNat p⟩ (Aff.smul (SQ.ofNat (4 * m))
      (edgeAff s M k i))]
  | _ => []

/-- The weighted cost of the rows at `x`. -/
def rowsCost (s : NQ) (M k : ℕ) (x : NQ) (rows : List (Row × NQ)) : SQ :=
  rows.foldr (fun r t => SQ.add (SQ.mul (SQ.ofNQ r.2) (costAt (r.1.cost s M k) x)) t) (SQ.ofNat 0)

/-- The weighted coefficient of the rows on the physical bin `r`. -/
def rowsCoef (M : ℕ) (rows : List (Row × NQ)) (r : ℕ) : SQ :=
  rows.foldr (fun w t => SQ.add (SQ.mul (SQ.ofNQ w.2) (w.1.coef M r)) t) (SQ.ofNat 0)

/-! ## Forbidden pieces -/

/-- The family-2 prefix cutoff of a branch. -/
def fam2Cutoff (s : NQ) (K branch : ℕ) : Aff :=
  match branch with
  | 0 => Aff.const (SQ.ofNQ s)
  | 1 => ⟨frac 1 4, SQ.divNat (twoKm1 K) 4⟩
  | _ => Aff.scale (SQ.ofNat (K + 1))

/-- The family-3 gates with prefix cutoff `s`, nonnegative at the member scale `ζ`. -/
def gates3s (s B : NQ) (K : ℕ) : List Aff2 :=
  [⟨SQ.sub (SQ.ofNat 1) (SQ.nsmul 2 (SQ.ofNQ s)), SQ.ofNat 1, SQ.ofNat 0⟩,
   ⟨SQ.negate (SQ.ofNQ s), SQ.ofNat K, SQ.ofNat 1⟩,
   ⟨SQ.sub (SQ.ofNat 1) (SQ.nsmul 4 (SQ.ofNQ s)), twoKm1 K, SQ.ofNat 0⟩,
   ⟨SQ.ofNQ B, SQ.negate (frac K 4), SQ.ofNat 0⟩]

/-- The family-3 gates with the shell reflected in `n - j z - p x`, nonnegative at `ζ`. With
`w = 1 + (2K - 1) ζ`, `T = w / 4` and the center `c = (1 - j ζ - p a) / 2`, they are `w ≥ 0`,
`T ≤ s`, `w / 2 ≤ 1 + ζ`, `T - K ζ ≤ a`, `K ζ / 4 + (c - T) ≤ B` and `K ζ / 4 + (s - c) ≤ B`. -/
def gates3t (s B : NQ) (K j p : ℕ) : List Aff2 :=
  [⟨SQ.ofNat 1, twoKm1 K, SQ.ofNat 0⟩,
   ⟨SQ.sub (SQ.ofNQ s) (frac 1 4), SQ.negate (SQ.divNat (twoKm1 K) 4), SQ.ofNat 0⟩,
   ⟨frac 1 2, SQ.sub (SQ.ofNat 1) (SQ.divNat (twoKm1 K) 2), SQ.ofNat 0⟩,
   ⟨SQ.negate (frac 1 4), SQ.sub (SQ.ofNat K) (SQ.divNat (twoKm1 K) 4), SQ.ofNat 1⟩,
   ⟨SQ.sub (SQ.ofNQ B) (frac 1 4), SQ.add (SQ.divNat (SQ.sub (twoKm1 K) (SQ.ofNat K)) 4)
      (frac j 2), frac p 2⟩,
   ⟨SQ.add (SQ.sub (SQ.ofNQ B) (SQ.ofNQ s)) (frac 1 2), SQ.sub (SQ.negate (frac K 4))
      (frac j 2), SQ.negate (frac p 2)⟩]

/-- The family interval of a source, and its gates: affine functions of the scale, and
affine functions of `ζ` and the scale required at both ends. -/
def Source.parts (s B : NQ) : Source → Aff × Aff × List Aff × List Aff2
  | .fam2 K branch =>
      let T := fam2Cutoff s K branch
      let δ : Aff := ⟨SQ.ofNQ B, SQ.negate (frac K 4)⟩
      (Aff.sub (Aff.sub (Aff.const (SQ.ofNat 1)) (Aff.smul (SQ.ofNat 2) T))
          (Aff.smul (SQ.ofNat 2) δ),
        Aff.add (Aff.const (SQ.sub (SQ.ofNat 1) (SQ.nsmul 2 (SQ.ofNQ s))))
          (Aff.smul (SQ.ofNat 2) δ),
        [T, Aff.sub (Aff.const (SQ.ofNQ s)) T,
          Aff.sub ⟨SQ.ofNat 1, SQ.ofNat 1⟩ (Aff.smul (SQ.ofNat 2) T),
          Aff.sub (Aff.scale (SQ.ofNat (K + 1))) T,
          Aff.sub ⟨SQ.ofNat 1, twoKm1 K⟩ (Aff.smul (SQ.ofNat 4) T)], [])
  | .fam3s K L₀ L₁ U₀ U₁ => (⟨L₀, L₁⟩, ⟨U₀, U₁⟩, [⟨L₀, L₁⟩], gates3s s B K)
  | .fam3t K j p L₀ L₁ U₀ U₁ => (⟨L₀, L₁⟩, ⟨U₀, U₁⟩, [⟨L₀, L₁⟩], gates3t s B K j p)

/-- Whether a source excludes the closed interval of its gates. -/
def Source.closed : Source → Bool
  | .fam2 _ _ => false
  | _ => true

/-- The source is valid: a family-2 branch exists. -/
def Source.valid : Source → Bool
  | .fam2 _ branch => Nat.ble branch 2
  | _ => true

/-- A piece with ends `lu` over `Q` lies inside its pulled-back family interval at `x`, and its
family gates hold there. Its lower end is positive, since the limit `0` is never excluded. -/
def Piece.ok (s B : NQ) (x : NQ) (Q : ℕ) (pc : Piece) (lu : ℕ × ℕ) : Bool :=
  let e := pc.src.parts s B
  let L := e.1.eval x
  let U := e.2.1.eval x
  let jx := SQ.ofNQ (NQ.nsmul pc.j x)
  Nat.ble 1 pc.h && pc.src.valid && Nat.ble 1 lu.1 &&
    e.2.2.1.all (fun g => SQ.le (SQ.ofNat 0) (g.eval x)) &&
    e.2.2.2.all (fun g => SQ.le (SQ.ofNat 0) (g.eval L x) && SQ.le (SQ.ofNat 0) (g.eval U x)) &&
    SQ.le (SQ.nsmul Q (SQ.divNat (SQ.sub L jx) pc.h)) (SQ.ofNat lu.1) &&
    SQ.le (SQ.ofNat lu.2) (SQ.nsmul Q (SQ.divNat (SQ.sub U jx) pc.h))

/-- Consecutive pieces of a hole overlap, or touch where a closed piece holds the contact. -/
def chainOK : List Piece → List (ℕ × ℕ) → Bool
  | p₁ :: p₂ :: ps, lu₁ :: lu₂ :: lus =>
      Nat.blt lu₁.1 lu₁.2 && (Nat.blt lu₂.1 lu₁.2 ||
        (Nat.beq lu₂.1 lu₁.2 && (p₁.src.closed || p₂.src.closed))) &&
      chainOK (p₂ :: ps) (lu₂ :: lus)
  | [_], [_] => true
  | _, _ => false

/-- The pieces of every hole at a knot. -/
def holesOK (s B : NQ) (x : NQ) (Q : ℕ) : List (List Piece) → List (List (ℕ × ℕ)) → Bool
  | h :: hs, v :: vs => chainOK h v && Nat.beq h.length v.length &&
      (h.zip v).all (fun pv => pv.1.ok s B x Q pv.2) && holesOK s B x Q hs vs
  | [], [] => true
  | _, _ => false


/-! ## Knots -/

/-- The edge `r` of all bins: a host edge, or a physical edge. -/
def Cell.edge (c : Cell) (s : NQ) (r : ℕ) : Aff :=
  cond (Nat.blt r c.hosts.length) (Aff.const (SQ.ofNQ (c.hosts.getD r (NQ.ofNat 0))))
    (edgeAff s c.M c.k (r - c.hosts.length))

/-- The exact values at a knot. -/
def Cell.frameOK (c : Cell) (s B : NQ) (fr : Frame) : Bool :=
  let K := c.hosts.length + c.k
  Nat.ble 1 fr.Q && NQ.le (NQ.ofNat fr.a) (NQ.nsmul fr.Q fr.x) &&
    NQ.le (NQ.nsmul fr.Q fr.x) (NQ.ofNat fr.a) &&
    c.rays.all (fun r => Nat.beq (fr.Q % r.den) 0) &&
    Nat.beq fr.edges.length (K + 1) &&
    (List.range (K + 1)).all (fun r => SQ.le (SQ.ofNat (fr.edges.getD r 0))
      (SQ.nsmul fr.Q ((c.edge s r).eval fr.x)) && SQ.le (SQ.nsmul fr.Q ((c.edge s r).eval fr.x))
      (SQ.ofNat (fr.edges.getD r 0))) &&
    holesOK s B fr.x fr.Q c.holes fr.pieces &&
    c.rows.all (fun w => (w.1.gates s c.M c.k).all fun g => SQ.le (SQ.ofNat 0) (g.eval fr.x))

/-! ## Strips -/

/-- The ends of every hole at a knot. -/
def holeEnds (fr : Frame) : List (ℕ × ℕ) :=
  fr.pieces.map fun v => ((v.headD (0, 0)).1, (v.getLastD (0, 0)).2)

/-- `X ≤ low t`, for the low position of level `t - level` at offset `O` and cuts. -/
def geLow (a O lA lS X t : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add X (Nat.mul level a)) lS) (Nat.add (Nat.add O lA) (Nat.mul t a))

/-- `high t ≤ X`. -/
def leHigh (a O hA hS X t : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add O hA) (Nat.mul t a)) (Nat.add (Nat.add X (Nat.mul level a)) hS)

/-- The listed positions of a ray lie in their bins. -/
def binsOK (K a O lA lS hA hS : ℕ) (E : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | t, b :: bs => Nat.blt b K && geLow a O lA lS (E.getD (b + 1) 0) t &&
      leHigh a O hA hS (E.getD b 0) t && binsOK K a O lA lS hA hS E (t - 1) bs

/-- The positions of one ray over a strip with cuts `c₀ ≤ c₁`, at one knot. -/
def rayOK (K : ℕ) (fr : Frame) (H : List (ℕ × ℕ)) (c₀ c₁ : ℕ) (ray : Ray) (rc : RayCfg) : Bool :=
  let O := Nat.mul ray.num (Nat.div fr.Q ray.den)
  let lA := cond ray.plus c₀ 0
  let lS := cond ray.plus 0 c₁
  let hA := cond ray.plus c₁ 0
  let hS := cond ray.plus 0 c₀
  let t := rc.top - rc.bins.length
  Nat.ble rc.bins.length rc.top &&
    geLow fr.a O lA lS (fr.edges.getD 0 0) (rc.top + 1) &&
    binsOK K fr.a O lA lS hA hS fr.edges rc.top rc.bins &&
    (match rc.stop with
      | 0 => leHigh fr.a O hA hS (fr.edges.getD K 0) t
      | f + 1 => Nat.blt f H.length && geLow fr.a O lA lS (H.getD f (0, 0)).1 t &&
          leHigh fr.a O hA hS (H.getD f (0, 0)).2 t)

/-- The positions of all rays over a strip, at one knot. -/
def raysOK (K : ℕ) (fr : Frame) (H : List (ℕ × ℕ)) (c₀ c₁ : ℕ) : List Ray → List RayCfg → Bool
  | r :: rs, rc :: rcs => rayOK K fr H c₀ c₁ r rc && raysOK K fr H c₀ c₁ rs rcs
  | [], [] => true
  | _, _ => false

/-- Every strip of a subcell at both knots. -/
def stripsOK (K : ℕ) (rays : List Ray) (configs : List (List RayCfg)) (f₀ f₁ : Frame)
    (H₀ H₁ : List (ℕ × ℕ)) : List (ℕ × ℕ) → List ℕ → Bool
  | u :: v :: cs, i :: is =>
      Nat.ble u.1 v.1 && Nat.ble u.2 v.2 && Nat.blt i configs.length &&
        raysOK K f₀ H₀ u.1 v.1 rays (configs.getD i []) &&
        raysOK K f₁ H₁ u.2 v.2 rays (configs.getD i []) &&
        stripsOK K rays configs f₀ f₁ H₀ H₁ (v :: cs) is
  | [_], [] => true
  | _, _ => false

/-- The strip sum `∑ g (v' - v)` of the claimed values over the cuts at one knot. -/
def phaseSum (values : List ℕ) : List ℕ → List ℕ → ℕ
  | v :: v' :: vs, i :: is => Nat.add (Nat.mul (values.getD i 0) (Nat.sub v' v))
      (phaseSum values (v' :: vs) is)
  | _, _ => 0

/-- The bound at one knot: the row costs plus the strip sum are at most `B`. -/
def Cell.boundOK (c : Cell) (s B : NQ) (fr : Frame) (cuts : List ℕ) (cfgs : List ℕ) : Bool :=
  SQ.le (SQ.add (rowsCost s c.M c.k fr.x c.rows)
    (SQ.ofNQ (NQ.ofFrac (phaseSum c.values cuts cfgs) (c.wden * fr.Q)))) (SQ.ofNQ B)

/-- One subcell between the knots `f₀` and `f₁`. -/
def Cell.subcellOK (c : Cell) (s B : NQ) (f₀ f₁ : Frame) (sub : Subcell) : Bool :=
  let K := c.hosts.length + c.k
  Nat.beq (sub.cuts.headD (1, 1)).1 0 && Nat.beq (sub.cuts.headD (1, 1)).2 0 &&
    Nat.beq (sub.cuts.getLastD (0, 0)).1 f₀.a && Nat.beq (sub.cuts.getLastD (0, 0)).2 f₁.a &&
    stripsOK K c.rays c.configs f₀ f₁ (holeEnds f₀) (holeEnds f₁) sub.cuts sub.cfgs &&
    c.boundOK s B f₀ (sub.cuts.map Prod.fst) sub.cfgs &&
    c.boundOK s B f₁ (sub.cuts.map Prod.snd) sub.cfgs

/-- Every subcell between consecutive knots. -/
def Cell.subcellsOK (c : Cell) (s B : NQ) : List Frame → List Subcell → Bool
  | f₀ :: f₁ :: fs, sub :: subs => c.subcellOK s B f₀ f₁ sub && c.subcellsOK s B (f₁ :: fs) subs
  | [_], [] => true
  | _, _ => false

/-! ## The value of a configuration -/

/-- A signed integer `pos - neg`. -/
abbrev Signed := ℕ × ℕ

/-- The sum of signed integers. -/
def sadd (u v : Signed) : Signed := (Nat.add u.1 v.1, Nat.add u.2 v.2)

/-- The larger of two signed integers. -/
def smax (u v : Signed) : Signed := cond (Nat.ble (Nat.add u.1 v.2) (Nat.add v.1 u.2)) v u

/-- The prefix sums of the weights of a ray's listed bins, from the empty segment. -/
def prefixValues (w : List Signed) : Signed → List ℕ → List Signed
  | t, [] => [t]
  | t, b :: bs => t :: prefixValues w (sadd t (w.getD b (0, 0))) bs

/-- Whether option `o` of ray `c` is compatible with option `o'` of ray `p`. -/
def compat (cfg : List RayCfg) (c o p o' : ℕ) : Bool :=
  Nat.beq o 0 || Nat.beq o' 0 ||
    Nat.ble (o + o' + 2 * level) ((cfg.getD c ⟨0, [], 0⟩).top + (cfg.getD p ⟨0, [], 0⟩).top + 1)

/-- The best value of ray `c` compatible with option `o'` of ray `p`. -/
def bestCompat (cfg : List RayCfg) (tab : List (List Signed)) (c p o' : ℕ) : Signed :=
  ((List.range ((tab.getD c []).length)).zip (tab.getD c [])).foldl
    (fun acc ov => cond (compat cfg c ov.1 p o') (smax acc ov.2) acc)
    ((tab.getD c []).getD 0 (0, 0))

/-- Eliminate ray `c` into its parent `p`. -/
def elimStep (cfg : List RayCfg) (tab : List (List Signed)) (c p : ℕ) : List (List Signed) :=
  tab.set p (((List.range ((tab.getD p []).length)).zip (tab.getD p [])).map fun ov =>
    sadd ov.2 (bestCompat cfg tab c p ov.1))

/-- The largest entry of a nonempty list. -/
def listMax (l : List Signed) : Signed := l.foldl smax (l.headD (0, 0))

/-- The best value of a configuration over the choices of top segments that respect the
conflict forest, after the given eliminations. -/
def Cell.configValue (c : Cell) (cfg : List RayCfg) : Signed :=
  let tab₀ := (c.rays.zip cfg).map fun rr =>
    prefixValues (c.weights.getD rr.1.group []) (0, 0) rr.2.bins
  let tab := c.elim.foldl (fun t e => elimStep cfg t e.1 e.2) tab₀
  ((List.range tab.length).zip tab).foldl (fun acc rt =>
    cond (c.elim.any fun e => Nat.beq e.1 rt.1) acc (sadd acc (listMax rt.2))) (0, 0)

/-- Every claimed configuration value bounds its best value. -/
def Cell.valuesOK (c : Cell) : Bool :=
  Nat.beq c.values.length c.configs.length &&
    (c.configs.zip c.values).all fun cv =>
      Nat.beq cv.1.length c.rays.length &&
        Nat.ble (c.configValue cv.1).1 (cv.2 + (c.configValue cv.1).2)

/-! ## A cell -/

/-- The elimination order removes each ray at most once along a witnessed conflict. -/
def elimOK (R : ℕ) (conflicts : List (ℕ × ℕ × ℕ)) : List ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | dead, e :: es => Nat.blt e.1 R && Nat.blt e.2 R && !Nat.beq e.1 e.2 &&
      !(dead.contains e.1) && !(dead.contains e.2) &&
      conflicts.any (fun cf => (Nat.beq cf.1 e.1 && Nat.beq cf.2.1 e.2) ||
        (Nat.beq cf.1 e.2 && Nat.beq cf.2.1 e.1)) &&
      elimOK R conflicts (e.1 :: dead) es

/-- The structural checks of a cell: mesh, hosts, rays, conflicts, eliminations, rows and the
residual identity of the weights. -/
def Cell.headOK (c : Cell) (s : NQ) (D : ℕ) : Bool :=
  let K := c.hosts.length + c.k
  let R := c.rays.length
  NQ.lt (NQ.ofNat 0) c.lo && NQ.lt c.lo c.hi && Nat.ble 1 c.M && Nat.ble 1 c.k &&
    NQ.le s (NQ.add c.lo (NQ.divNat (NQ.nsmul c.k c.lo) c.M)) &&
    NQ.le (NQ.add c.hi (NQ.divNat (NQ.nsmul (c.k - 1) c.hi) c.M)) s &&
    c.hosts.all (fun t => NQ.lt s t) &&
    (c.hosts.zip c.hosts.tail).all (fun tt => NQ.le tt.2 tt.1) &&
    c.rays.all (fun r => Nat.ble 1 r.den && Nat.beq (D % r.den) 0 &&
      Nat.blt r.group c.weights.length) &&
    c.conflicts.all (fun cf => Nat.blt cf.1 R && Nat.blt cf.2.1 R && Nat.ble 1 cf.2.2 &&
      Nat.beq (D % cf.2.2) 0 &&
      (c.rays.getD cf.1 ⟨0, 1, false, 0⟩).plus && !(c.rays.getD cf.2.1 ⟨0, 1, false, 0⟩).plus &&
      Nat.beq (((c.rays.getD cf.1 ⟨0, 1, false, 0⟩).num *
            (c.rays.getD cf.2.1 ⟨0, 1, false, 0⟩).den +
        (c.rays.getD cf.2.1 ⟨0, 1, false, 0⟩).num * (c.rays.getD cf.1 ⟨0, 1, false, 0⟩).den) *
          cf.2.2) ((c.rays.getD cf.1 ⟨0, 1, false, 0⟩).den *
            (c.rays.getD cf.2.1 ⟨0, 1, false, 0⟩).den)) &&
    elimOK R c.conflicts [] c.elim &&
    c.rows.all (fun w => w.1.ok D c.k) &&
    Nat.ble 1 c.wden && c.weights.all (fun g => Nat.beq g.length K) &&
    (List.range K).all fun r =>
      let lam := cond (Nat.blt r c.hosts.length) (SQ.ofNat 0)
        (SQ.sub (SQ.ofNat 1) (rowsCoef c.M c.rows (r - c.hosts.length)))
      let tot := c.rays.foldr (fun ray t => sadd ((c.weights.getD ray.group []).getD r (0, 0)) t)
        (0, 0)
      SQ.le (SQ.nsmul c.wden lam) (SQ.sub (SQ.ofNat tot.1) (SQ.ofNat tot.2)) &&
        SQ.le (SQ.sub (SQ.ofNat tot.1) (SQ.ofNat tot.2)) (SQ.nsmul c.wden lam)

/-- Everything of a cell but its strips: the structure, the knots and the configuration
values. -/
def Cell.headAll (c : Cell) (s B : NQ) (D : ℕ) : Bool :=
  c.headOK s D && NQ.le (c.frames.headD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x c.lo &&
    NQ.le c.lo (c.frames.headD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x &&
    NQ.le (c.frames.getLastD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x c.hi &&
    NQ.le c.hi (c.frames.getLastD ⟨NQ.ofNat 0, 0, 0, [], []⟩).x &&
    (c.frames.zip c.frames.tail).all (fun ff => NQ.lt ff.1.x ff.2.x) &&
    c.frames.all (c.frameOK s B) && c.valuesOK

/-- A phase cell passes at the cutoff `s`, benchmark `B` and divisor `D`. -/
def Cell.ok (c : Cell) (s B : NQ) (D : ℕ) : Bool :=
  c.headAll s B D && c.subcellsOK s B c.frames c.subcells

/-- The subcells may be checked in two parts that share the knot `t`. -/
theorem Cell.subcellsOK_split {c : Cell} {s B : NQ} (t : ℕ) :
    ∀ {fs : List Frame} {ss : List Subcell},
      c.subcellsOK s B (fs.take (t + 1)) (ss.take t) = true →
      c.subcellsOK s B (fs.drop t) (ss.drop t) = true → c.subcellsOK s B fs ss = true := by
  induction t with
  | zero =>
    intro fs ss _ h
    simpa using h
  | succ t ih =>
    intro fs ss h₁ h₂
    rcases fs with _ | ⟨f₀, _ | ⟨f₁, fs⟩⟩ <;> rcases ss with _ | ⟨sub, ss⟩ <;>
      simp only [List.take_succ_cons, List.take_nil, Cell.subcellsOK, Bool.and_eq_true,
        Bool.false_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 (by simpa using h₂)⟩

/-- The subcells from the knot `i` on pass if those from `i` to `j` and from `j` on do. -/
theorem Cell.subcellsOK_drop {c : Cell} {s B : NQ} {fs : List Frame} {ss : List Subcell}
    {i j : ℕ} (hij : i ≤ j)
    (h₁ : c.subcellsOK s B ((fs.drop i).take (j - i + 1)) ((ss.drop i).take (j - i)) = true)
    (h₂ : c.subcellsOK s B (fs.drop j) (ss.drop j) = true) :
    c.subcellsOK s B (fs.drop i) (ss.drop i) = true :=
  Cell.subcellsOK_split (j - i) h₁
    (by rwa [List.drop_drop, List.drop_drop, Nat.add_sub_cancel' hij])

end Erdos361.Certificates.Cert8A
