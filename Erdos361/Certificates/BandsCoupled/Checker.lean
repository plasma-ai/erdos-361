module

public import Erdos361.Certificates.BandsScalar.ProfileSound

/-! # Coupled rank tables and cells on reciprocal bands 10 through 17

A rank table lists plateaus of arities. At the first arity of a plateau the checker
enumerates every admissible own index below `ownBound` and confirms that one of the
applicable density caps, and one of the applicable strip caps, is below the plateau
values. Caps are compared on the grid `1 / grid`. The cells and the initial staircase
then add the grid values of the rows with `Nat` arithmetic.
-/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

open BandsScalar (top baseline frozenArity reciprocal same)

/-- Rank caps and integral terms are rounded up to multiples of `1 / grid`. -/
def grid : ℕ := 1000000000000

/-- Own indices below this bound are enumerated; larger ones use the reciprocal tail. -/
def ownBound : ℕ := 800

/-- Fixed anchor indices are enumerated below this bound. -/
def anchorBound : ℕ := 240

/-- Mixed-word indices are enumerated below this bound. -/
def mixedBound : ℕ := 110

/-- A projection bound inherited from a higher row. -/
inductive Spec where
  /-- Density and terminal strip caps. -/
  | scalar (cap strip : NQ)
  /-- At most `j` classes modulo `d`. -/
  | fixed (d j : ℕ)

/-- The density cap of a projection bound. -/
def Spec.cap : Spec → NQ
  | .scalar c _ => c
  | .fixed d j => NQ.ofFrac j d

/-- The strip cap of a projection bound. -/
def Spec.strip : Spec → NQ
  | .scalar _ s => s
  | .fixed d j => NQ.ofFrac j d

/-- Equality of projection bounds, by their literal fields. -/
def Spec.same : Spec → Spec → Bool
  | .scalar c s, .scalar c' s' => Nat.beq c.num c'.num && Nat.beq c.denPred c'.denPred &&
      Nat.beq s.num s'.num && Nat.beq s.denPred s'.denPred
  | .fixed d j, .fixed d' j' => Nat.beq d d' && Nat.beq j j'
  | _, _ => false

/-- Equality of lists of projection bounds. -/
def specsSame : List Spec → List Spec → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.same q && specsSame ps qs
  | _, _ => false

/-- The sharp number of compatible label pairs, as `crtPairCap` with `Bool` comparisons. -/
def pairCap (b₀ b j₀ j : ℕ) : ℕ :=
  let q₀ := Nat.div j₀ b₀
  let q := Nat.div j b
  cond (Nat.blt q₀ q) (Nat.mul j₀ b)
    (cond (Nat.blt q q₀) (Nat.mul b₀ j)
      (Nat.add (Nat.mul (Nat.mul q₀ b₀) b) (Nat.mul (Nat.mod j₀ b₀) (Nat.mod j b))))

/-- The joint numerator: the joint density bound is this over `d₀ * d`. -/
def jointNum (d₀ j₀ d j : ℕ) : ℕ :=
  let g := Nat.gcd d₀ d
  Nat.mul (pairCap (Nat.div d₀ g) (Nat.div d g) j₀ j) g

/-- `num / den ≤ v / grid` by cross multiplication. -/
def gridLE (num den v : ℕ) : Bool := Nat.ble (Nat.mul num grid) (Nat.mul v den)

/-- The density bound of a projection on a row of own index `d` with `j` classes is at
most `v / grid`. -/
def Spec.densLE (d j v : ℕ) : Spec → Bool
  | .scalar c _ => gridLE c.num c.den v
  | .fixed d₀ j₀ => gridLE (jointNum d₀ j₀ d j) (Nat.mul d₀ d) v

/-- The strip bound of a projection on a row of own index `d` with `j` classes is at
most `v / grid`. -/
def Spec.stripLE (d j v : ℕ) : Spec → Bool
  | .scalar _ s => gridLE s.num s.den v
  | .fixed d₀ j₀ => gridLE (jointNum d₀ j₀ d j) (Nat.mul d₀ d) v

/-- The own index has the half-density condition. -/
def halfAt (J : ℕ) (half : List ℕ) (d : ℕ) : Bool := Nat.blt d J || half.any (Nat.beq d)

/-- A constant piece of a rank table from its starting arity onwards. The density and
strip values are numerators over `grid`. -/
structure Plateau where
  /-- The first arity. -/
  start : ℕ
  /-- The density value. -/
  dens : ℕ
  /-- The strip value. -/
  strip : ℕ

/-- The largest class count allowed at own index `d` by arity `h`. -/
def classBound (h d : ℕ) : ℕ := Nat.min (Nat.succ (Nat.div (Nat.sub d 2) h)) d

/-- One admissible order of one plateau: a density cap and a strip cap are below its values. -/
def orderOK (m J : ℕ) (half : List ℕ) (specs : List Spec) (p : Plateau) (d : ℕ) : Bool :=
  Nat.beq (Nat.mod m d) 0 ||
    (let j := classBound p.start d
     (gridLE j (cond (halfAt J half d) (Nat.mul 2 d) d) p.dens ||
        specs.any (Spec.densLE d j p.dens)) &&
      (gridLE j d p.strip || specs.any (Spec.stripLE d j p.strip)))

/-- The test holds at `n` consecutive integers from `d`. -/
def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, d => f d && allFrom f n (Nat.succ d)

/-- Every own index from 2 to `ownBound - 1` passes at one plateau. -/
def plateauOK (m J : ℕ) (half : List ℕ) (specs : List Spec) (p : Plateau) : Bool :=
  allFrom (orderOK m J half specs p) (Nat.sub ownBound 2) 2

/-- Later plateaus start at increasing arities and pass. -/
def laterOK (m J : ℕ) (half : List ℕ) (specs : List Spec) : ℕ → List Plateau → Bool
  | _, [] => true
  | h, p :: ps =>
    Nat.blt h p.start && plateauOK m J half specs p && laterOK m J half specs p.start ps

/-- A nonempty table starting at `hmin` whose plateaus pass. -/
def tableOK (m J : ℕ) (half : List ℕ) (specs : List Spec) (hmin : ℕ) : List Plateau → Bool
  | [] => false
  | p :: ps =>
    Nat.beq p.start hmin && plateauOK m J half specs p && laterOK m J half specs p.start ps

/-- The plateau containing an arity, given the plateau before the list. -/
def lookup (v : Plateau) : List Plateau → ℕ → Plateau
  | [], _ => v
  | p :: ps, h => cond (Nat.blt h p.start) v (lookup p ps h)

/-- The plateau of a table at an arity; an arity below the table has values one. -/
def tableAt : List Plateau → ℕ → Plateau
  | [], _ => ⟨0, grid, grid⟩
  | p :: ps, h => cond (Nat.blt h p.start) ⟨0, grid, grid⟩ (lookup p ps h)

/-- `a / b` rounded up. -/
def ceilDiv (a b : ℕ) : ℕ := Nat.div (Nat.add a (Nat.sub b 1)) b

/-- A rational rounded up to the grid. -/
def gridUp (q : NQ) : ℕ := ceilDiv (Nat.mul q.num grid) q.den

/-- A grid numerator as a rational. -/
def gq (v : ℕ) : NQ := ⟨v, Nat.sub grid 1⟩

/-- The grid bound of `1/h + 1/ownBound`. -/
def tailNum (h : ℕ) : ℕ := ceilDiv (Nat.mul grid (Nat.add ownBound h)) (Nat.mul ownBound h)

/-- The density bound of a nonterminal row: the table, or the large-index tail under the cap. -/
def rowNum (p : Plateau) (h c : ℕ) : ℕ := Nat.max p.dens (Nat.min (tailNum h) c)

/-- The tables of one set of projection bounds above and below the low height. -/
structure Layered where
  /-- Rows above the low height. -/
  above : List Plateau
  /-- Rows at or below the low height. -/
  below : List Plateau

/-- The grid caps of a list of projection bounds, each at most one. -/
def capsUp (specs : List Spec) : ℕ × ℕ :=
  (specs.foldl (fun c sp => Nat.min c (gridUp sp.cap)) grid,
    specs.foldl (fun c sp => Nat.min c (gridUp sp.strip)) grid)

/-- The tables and caps applying to rows, with an optional anchor height. -/
structure View where
  /-- The anchor height, zero if there is none. -/
  height : NQ
  /-- The tables of the top alone. -/
  plain : Layered
  /-- The caps of the top alone. -/
  plainCaps : ℕ × ℕ
  /-- The tables of the top and the anchor. -/
  anch : Layered
  /-- The caps of the top and the anchor. -/
  anchCaps : ℕ × ℕ

/-- The table and the grid caps for a row of height at most `t`. -/
def View.pick (v : View) (low t : NQ) : List Plateau × ℕ × ℕ :=
  let L := cond (t.le v.height) v.anch v.plain
  let c := cond (t.le v.height) v.anchCaps v.plainCaps
  (cond (t.le low) L.below L.above, c)

/-- The grid density bound of nonterminal row `i` at spacing `l`. -/
def rowValue (v : View) (low s l : NQ) (i : ℕ) : ℕ :=
  let t := s.tsub (NQ.nsmul i l)
  let q := v.pick low t
  let h := frozenArity s l i
  rowNum (tableAt q.1 h) h q.2.1

/-- Sum of natural numbers. -/
def sumNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (sumNat xs)

/-- The grid sum of the first `n` row bounds. -/
def rowsSum (v : View) (low s l : NQ) (n : ℕ) : ℕ :=
  sumNat ((List.range n).map (rowValue v low s l))

/-- The terminal bound at left end `l`, right end `u` and `M` rows. -/
def lastBound (v : View) (low s l u : NQ) (M : ℕ) : NQ :=
  let i := Nat.sub M 1
  let t := s.tsub (NQ.nsmul i l)
  let w := s.tsub (NQ.nsmul M l)
  let q := v.pick low t
  let h := frozenArity s l i
  let p := tableAt q.1 h
  let c := gq q.2.1
  let cs := gq q.2.2
  let own := ((u.mul (gq p.dens)).min (w.mul (gq p.strip))).max
    ((w.mul ((gq (tailNum h)).min cs)).max (u.mul ((gq (ceilDiv grid h)).min c)))
  ((own.min (w.mul cs)).min (u.mul c)).min w

/-- A mixed word on rows `i₁ < i₂` with multiplicities `r, u` and claimed pair bound `W`. -/
structure Word where
  /-- The first row. -/
  first : ℕ
  /-- The second row. -/
  second : ℕ
  /-- The multiplicity of the first row. -/
  r : ℕ
  /-- The multiplicity of the second row. -/
  u : ℕ
  /-- The claimed bound on the two row densities, over `grid`. -/
  bound : ℕ

/-- The grid density bound used in a mixed word at own index `d` with `j` classes. -/
def mixedDens (J : ℕ) (tp : Spec) (d j : ℕ) : ℕ :=
  Nat.min (ceilDiv (Nat.mul j grid) (cond (Nat.blt d J) (Nat.mul 2 d) d))
    (match tp with
      | .scalar c _ => gridUp c
      | .fixed d₀ j₀ => ceilDiv (Nat.mul (jointNum d₀ j₀ d j) grid) (Nat.mul d₀ d))

/-- Every split of the mixed Kneser budget at index `d` stays below the claim. -/
def mixedOrderOK (m J : ℕ) (tp : Spec) (w : Word) (R₁ R₂ d : ℕ) : Bool :=
  Nat.beq (Nat.mod m d) 0 ||
    (List.range (Nat.succ (Nat.div (Nat.sub d 2) w.r))).all fun i =>
      let j₂ := Nat.min (Nat.succ (Nat.div (Nat.sub (Nat.sub d 2) (Nat.mul w.r i)) w.u)) d
      !Nat.ble (Nat.succ i) d ||
        Nat.ble (Nat.add (Nat.min (mixedDens J tp d (Nat.succ i)) R₁)
          (Nat.min (mixedDens J tp d j₂) R₂)) w.bound

/-- The budget constant of the large-index alternative of a mixed word. -/
def tailConst (w : Word) : NQ :=
  (NQ.ofNat 1).add (NQ.ofFrac (Nat.sub (Nat.add w.r w.u) 2) mixedBound)

/-- The largest sum `x₁ + x₂` with `x₁ ≤ L₁`, `x₂ ≤ L₂` and `r x₁ + u x₂ ≤ C`, filling first
the row of smaller multiplicity. -/
def tailSplit (C L₁ L₂ : NQ) (r u : ℕ) : NQ :=
  cond (Nat.ble r u)
    ((L₁.min (C.divNat r)).add (L₂.min ((C.tsub (NQ.nsmul r (L₁.min (C.divNat r)))).divNat u)))
    ((((C.tsub (NQ.nsmul u (L₂.min (C.divNat u)))).divNat r).min L₁).add (L₂.min (C.divNat u)))

/-- The large-index alternative of a mixed word stays below the claim. -/
def mixedTailOK (w : Word) (R₁ R₂ : ℕ) : Bool :=
  (tailSplit (tailConst w) (gq R₁) (gq R₂) w.r w.u).le (gq w.bound)

/-- A mixed word fits its strict budget and its pair bound holds. -/
def wordOK (m J : ℕ) (tp : Spec) (v : View) (low s l : NQ) (M : ℕ) (w : Word) : Bool :=
  let R₁ := rowValue v low s l w.first
  let R₂ := rowValue v low s l w.second
  let t₁ := s.tsub (NQ.nsmul w.first l)
  let t₂ := s.tsub (NQ.nsmul w.second l)
  Nat.blt w.first w.second && Nat.blt w.second (Nat.sub M 1) && Nat.blt 0 w.r && Nat.blt 0 w.u &&
    (NQ.nsmul (Nat.sub M 1) l).le s &&
    ((NQ.nsmul w.r t₁).add (NQ.nsmul w.u t₂)).lt ((NQ.ofNat 1).add l) &&
    allFrom (mixedOrderOK m J tp w R₁ R₂) (Nat.sub mixedBound 2) 2 && mixedTailOK w R₁ R₂

/-- A cell `(lo, hi]` of `rows` samples, with its anchor height and an optional mixed word. -/
structure Cell where
  /-- The right end; the left end is the previous right end. -/
  hi : NQ
  /-- The number of samples. -/
  rows : ℕ
  /-- Zero, or one plus the index of the anchor height used. -/
  anchor : ℕ
  /-- An optional mixed word. -/
  word : List Word

/-- The cell bound is below the baseline for one view. -/
def cellBoundOK (m J k : ℕ) (tp : Spec) (v : View) (low lo : NQ) (c : Cell) : Bool :=
  let s := top k
  let base := rowsSum v low s lo (Nat.sub c.rows 1)
  let last := lastBound v low s lo c.hi c.rows
  match c.word with
  | [] => ((c.hi.mul (gq base)).add last).lt (baseline k)
  | w :: _ =>
    wordOK m J tp v low s lo c.rows w &&
      ((c.hi.mul (gq (Nat.add (Nat.sub (Nat.sub base (rowValue v low s lo w.first))
        (rowValue v low s lo w.second)) w.bound))).add last).lt (baseline k)

/-- The grid value of the staircase piece below the upper end `τ`. -/
def pieceValue (v : View) (low τ : NQ) : ℕ :=
  let q := v.pick low τ
  let h := NQ.floorNat ((NQ.ofNat 1).div τ)
  rowNum (tableAt q.1 h) h q.2.1

/-- Walk the decreasing positive breakpoints below `prevτ` and a piece of value `prev`.
Return the bottom value, the grid integral of the jumps and the validity of the walk. -/
def stairWalk (v : View) (low s : NQ) : NQ → ℕ → List NQ → ℕ × ℕ × Bool
  | _, prev, [] => (prev, 0, true)
  | prevτ, prev, τ :: τs =>
    let w := pieceValue v low τ
    let r := stairWalk v low s τ w τs
    (r.1, Nat.add (gridUp ((s.tsub τ).mul (gq (Nat.sub prev w)))) r.2.1,
      τ.lt prevτ && Nat.blt 0 τ.num && Nat.ble w prev && r.2.2)

/-- The staircase through the breakpoints bounds every scale up to `start` by `B`. -/
def stairOK (v : View) (low s B start : NQ) (taus : List NQ) : Bool :=
  let v₀ := pieceValue v low s
  let r := stairWalk v low s s v₀ taus
  r.2.2 && ((gq (Nat.add (gridUp (s.mul (gq r.1))) r.2.1)).add
    (start.mul (gq (Nat.sub v₀ r.1)))).le B

/-- The chain of cells from `lo` reaches the trim `A`, and each cell passes for every
view of its anchor height. -/
def chainOK (m J k : ℕ) (tp : Spec) (views : List (List View)) (low A : NQ) :
    NQ → List Cell → Bool
  | lo, [] => A.le lo
  | lo, c :: cs =>
    lo.lt c.hi && Nat.blt 0 c.rows && (NQ.nsmul c.rows c.hi).le (top k) &&
      (top k).le (NQ.nsmul (Nat.succ c.rows) lo) &&
      (match views[c.anchor]? with
        | some vs => !vs.isEmpty && vs.all (fun v => cellBoundOK m J k tp v low lo c)
        | none => false) &&
      chainOK m J k tp views low A c.hi cs

/-- Breakpoints of the staircase and tables of one anchor alternative. -/
structure Alt where
  /-- The tables of the top and the anchor alternative. -/
  tabs : Layered
  /-- The staircase breakpoints below the join, if the initial interval uses this height. -/
  stair : List NQ

/-- An anchor height and its alternatives, in the order of `anchorSpecs`. -/
structure Anchor where
  /-- The anchor height. -/
  height : NQ
  /-- The alternatives. -/
  alts : List Alt

/-- The certificate of one top alternative. -/
structure Branch where
  /-- The tables of the top alone. -/
  tabs : Layered
  /-- The anchor heights. -/
  anchors : List Anchor
  /-- Zero for the plain staircase, or one plus the anchor height of the staircase. -/
  integral : ℕ
  /-- The plain staircase breakpoints. -/
  stair : List NQ
  /-- The end of the initial interval. -/
  start : NQ
  /-- The cells after the initial interval. -/
  cells : List Cell

/-- The largest anchor class count at arity `h₀` and index `d`. -/
def anchorCap (h₀ : ℕ) : NQ := (reciprocal h₀).add (NQ.ofFrac 1 anchorBound)

/-- Every anchor alternative at arity `h₀`: the fixed indices below `anchorBound` whose
density exceeds the bounded cap, the bounded cap, and the reciprocal density. -/
def anchorSpecs (m h₀ : ℕ) : List Spec :=
  ((List.range anchorBound).filter fun d =>
      Nat.blt 1 d && !Nat.beq (Nat.mod m d) 0 &&
        !(NQ.ofFrac (classBound h₀ d) d).le (anchorCap h₀)).map
      (fun d => Spec.fixed d (classBound h₀ d)) ++
    [Spec.scalar (anchorCap h₀) (anchorCap h₀), Spec.scalar (reciprocal h₀) (NQ.ofNat 1)]

/-- The anchor arity `⌈1/t₀⌉ - 1`. -/
def anchorArity (t₀ : NQ) : ℕ := BandsScalar.beforeCeil ((NQ.ofNat 1).div t₀)

/-- Rows at or below this height have the half condition at `2k-1`; zero on other bands. -/
def lowHeight (k : ℕ) : NQ :=
  cond (Nat.beq k 10 || Nat.beq k 12) (NQ.ofFrac 1 (Nat.mul 2 k)) (NQ.ofNat 0)

/-- Both tables of one set of projection bounds pass from arity `hmin`. -/
def layeredOK (m J k : ℕ) (half : List ℕ) (specs : List Spec) (hmin : ℕ) (L : Layered) :
    Bool :=
  tableOK m J half specs hmin L.above &&
    (!(Nat.beq k 10 || Nat.beq k 12) ||
      tableOK m J (half ++ [Nat.sub (Nat.mul 2 k) 1]) specs
        (Nat.max hmin (Nat.sub (Nat.mul 2 k) 1)) L.below)

/-- The view of the top alone. -/
def plainView (tp : Spec) (b : Branch) : View :=
  ⟨NQ.ofNat 0, b.tabs, capsUp [tp], b.tabs, capsUp [tp]⟩

/-- The views of every alternative at one anchor height. -/
def anchorViews (m : ℕ) (tp : Spec) (b : Branch) (a : Anchor) : List View :=
  ((anchorSpecs m (anchorArity a.height)).zip a.alts).map fun q =>
    ⟨a.height, b.tabs, capsUp [tp], q.2.tabs, capsUp [tp, q.1]⟩

/-- One alternative of an anchor height passes its tables. -/
def altOK (m J k h₀ : ℕ) (half : List ℕ) (tp : Spec) (q : Spec × Alt) : Bool :=
  layeredOK m J k half [tp, q.1] (Nat.max k h₀) q.2.tabs

/-- All tables of an anchor height pass. -/
def anchorOK (m J k : ℕ) (half : List ℕ) (tp : Spec) (a : Anchor) : Bool :=
  let h₀ := anchorArity a.height
  let specs := anchorSpecs m h₀
  Nat.blt 0 a.height.num && a.height.le (top k) && Nat.beq specs.length a.alts.length &&
    (specs.zip a.alts).all (altOK m J k h₀ half tp)

/-- The half indices of a top alternative. -/
def topHalf (k : ℕ) : Spec → List ℕ
  | .fixed d _ => cond (Nat.beq k 10 && Nat.beq d 52) [26] []
  | .scalar _ _ => []

/-- The views of the plain rows and of every anchor height of a branch. -/
def branchViews (m : ℕ) (tp : Spec) (b : Branch) : List (List View) :=
  [plainView tp b] :: b.anchors.map (anchorViews m tp b)

/-- The initial staircase bounds every scale up to the start, for each view it uses. -/
def integralOK (m k : ℕ) (tp : Spec) (b : Branch) : Bool :=
  match b.integral with
  | 0 => stairOK (plainView tp b) (lowHeight k) (top k) (baseline k) b.start b.stair
  | i + 1 => match b.anchors[i]? with
    | some a => ((anchorViews m tp b a).zip a.alts).all fun q =>
        stairOK q.1 (lowHeight k) (top k) (baseline k) b.start q.2.stair
    | none => false

/-- The right end of the last cell, or `lo` if there is none. -/
def chainEnd (lo : NQ) (cs : List Cell) : NQ := (cs.getLast?.map Cell.hi).getD lo

/-- The Kneser bound below which an own index has the half condition. -/
def halfBound (k : ℕ) : ℕ := Nat.sub (Nat.mul 2 k) 2

/-- The tables of the top alone pass. -/
def tablesOK (m k : ℕ) (tp : Spec) (b : Branch) : Bool :=
  layeredOK m (halfBound k) k (topHalf k tp) [tp] k b.tabs

/-- Every listed anchor height passes. -/
def anchorsOK (m k : ℕ) (tp : Spec) (as : List Anchor) : Bool :=
  as.all (anchorOK m (halfBound k) k (topHalf k tp) tp)

/-- The conditions of one anchor height other than the tables of its alternatives. -/
def anchorHeadOK (m k : ℕ) (a : Anchor) : Bool :=
  Nat.blt 0 a.height.num && a.height.le (top k) &&
    Nat.beq (anchorSpecs m (anchorArity a.height)).length a.alts.length

/-- At most `n` alternatives of one anchor height, from position `lo`, pass their tables. -/
def altsOK (m k : ℕ) (tp : Spec) (a : Anchor) (lo n : ℕ) : Bool :=
  ((((anchorSpecs m (anchorArity a.height)).zip a.alts).drop lo).take n).all
    (altOK m (halfBound k) k (anchorArity a.height) (topHalf k tp) tp)

/-- The cells from `lo` reach `A` with the views of the branch. -/
def cellsOK (m k : ℕ) (A : NQ) (tp : Spec) (b : Branch) (lo : NQ) (cs : List Cell) : Bool :=
  chainOK m (halfBound k) k tp (branchViews m tp b) (lowHeight k) A lo cs

/-- The complete check of one top alternative with trim `A`. -/
def branchOK (m k : ℕ) (A : NQ) (tp : Spec) (b : Branch) : Bool :=
  tablesOK m k tp b && anchorsOK m k tp b.anchors && integralOK m k tp b &&
    cellsOK m k A tp b b.start b.cells

/-- The index of fixed top alternatives below which tops are enumerated. -/
def topBound (k : ℕ) : ℕ := cond (Nat.beq k 13) 1000 640

/-- The bounded scalar top cap is `1/k + 1/topProxy k`. -/
def topProxy (k : ℕ) : ℕ :=
  cond (Nat.beq k 14) 384 (cond (Nat.beq k 15) 256
    (cond (Nat.beq k 16 || Nat.beq k 17) 192 (topBound k)))

/-- The bounded scalar top cap. -/
def topCap (k : ℕ) : NQ := (reciprocal k).add (NQ.ofFrac 1 (topProxy k))

/-- A fixed top index that needs its own branch. -/
def retainedTop (m k d : ℕ) : Bool :=
  let j := Nat.succ (Nat.div (Nat.sub d 2) k)
  Nat.ble (Nat.sub (Nat.mul 2 k) 2) d && !Nat.beq (Nat.mod m d) 0 && Nat.ble 4 j &&
    !(Nat.beq j 4 && Nat.ble 11 k && Nat.ble (Nat.mul 3 d) (Nat.mul 10 k)) &&
    !(NQ.ofFrac j d).le (topCap k)

/-- Every top alternative of a band, in order. -/
def topSpecs (m k : ℕ) : List Spec :=
  [Spec.scalar (reciprocal k) (NQ.ofNat 1), Spec.scalar (topCap k) (topCap k)] ++
    ((List.range (topBound k)).filter (retainedTop m k)).map
      fun d => Spec.fixed d (Nat.succ (Nat.div (Nat.sub d 2) k))

end Erdos361.Certificates.BandsCoupled
