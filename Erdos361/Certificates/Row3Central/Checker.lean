module

public import Erdos361.Certificates.Kernel

/-! # The central grid of row 3: the checker

A leaf is a closed cell `[l, r]` of the scale `a` of the least positive member, on the bracket
`(d, k, H) = (1, 1, 16)` of the donor. An empty leaf excludes every donor top `b` because a
lower bound of `b` exceeds an upper bound. A covered leaf records bounds
`bm ≤ b ≤ bp` and cuts the prefix through `c = 67/220` into bins of width `1/4000` from `imin`
through `1218`. Each forbidden component `[g/4000, G/4000]` is covered by a chain of Lev
exclusions: the arity `h`, translated by `j` copies of the least member and `k` copies of the
donor top, forbids the open interval
`(1 - ((h - 2) bm + 2l + 2p) - j l - k bm, 1 - ((h - 2) r + 2bp - 2p) - j r - k bp)` with
`p = μ - 7r/8`. A range of bins is removed by the donor gap above `bp` or by a multiple inside
a component; the other bins lie in groups whose bins are pairwise incompatible, since a sum of
multiples of two of them lies inside a component. At most `218` groups bound the prefix mass by
`218/4000 < μ`. Comparisons avoid subtraction, so they compute on `NQ`. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Central

/-- A link of a chain: the Lev exclusion `(h, j, k)` covers the piece ending at `s`. -/
structure Link where
  /-- The Lev arity. -/
  h : ℕ
  /-- The copies of the least member. -/
  j : ℕ
  /-- The copies of the donor top. -/
  k : ℕ
  /-- The right end of the piece. -/
  s : NQ

/-- A forbidden component `[g/4000, G/4000]` with its covering chain. -/
structure Comp where
  /-- The first grid point. -/
  g : ℕ
  /-- The last grid point. -/
  G : ℕ
  /-- The chain of exclusions from `g/4000`. -/
  links : List Link

/-- The removed bins `lo..hi`: the donor gap when `u = 0`, else `u` times each bin lies inside
component `comp`. -/
structure Range where
  /-- The first bin. -/
  lo : ℕ
  /-- The last bin. -/
  hi : ℕ
  /-- The multiplier, `0` for the donor gap. -/
  u : ℕ
  /-- The index of the component. -/
  comp : ℕ

/-- A pair witness: `u` times an earlier bin plus `v` times this bin lies inside component
`comp`. -/
structure Wit where
  /-- The multiplier of the earlier bin. -/
  u : ℕ
  /-- The multiplier of this bin. -/
  v : ℕ
  /-- The index of the component. -/
  comp : ℕ

/-- A bin of a group with its witnesses against the earlier bins, newest first. -/
structure Entry where
  /-- The bin. -/
  bin : ℕ
  /-- The witnesses against the earlier bins of the group. -/
  wits : List Wit

/-- A leaf of the cover of `[91/1650, 67/1100]`. -/
structure Leaf where
  /-- The least scale. -/
  l : NQ
  /-- The greatest scale. -/
  r : NQ
  /-- Whether the leaf has no donor top. -/
  empty : Bool
  /-- A lower bound of the donor top. -/
  bm : NQ
  /-- An upper bound of the donor top. -/
  bp : NQ
  /-- The first bin. -/
  imin : ℕ
  /-- The forbidden components. -/
  comps : List Comp
  /-- The removed bin ranges. -/
  ranges : List Range
  /-- The groups of pairwise incompatible bins. -/
  groups : List (List Entry)

/-- The cutoff `67/220`. -/
def cut : NQ := ⟨67, 219⟩

/-- `μ = 3/55`. -/
def mu : NQ := ⟨3, 54⟩

/-- One. -/
def one : NQ := ⟨1, 0⟩

/-- The grid point `i/4000`. -/
def grid (i : ℕ) : NQ := ⟨i, 3999⟩

/-- The sum of a list. -/
def sum : List NQ → NQ
  | [] => ⟨0, 0⟩
  | x :: rest => NQ.add x (sum rest)

/-- A lower bound of the donor top exceeds an upper bound: `μ + l/8` or
`(1 + 2μ - 67r/4)/2` is at least `c - 4l` or `(1 - 2μ - l/4)/14`. -/
def emptyOK (l r : NQ) : Bool :=
  NQ.le cut (sum [mu, NQ.mul ⟨1, 7⟩ l, NQ.nsmul 4 l]) ||
  NQ.le one (sum [NQ.nsmul 16 mu, NQ.nsmul 2 l]) ||
  NQ.le (sum [NQ.nsmul 2 cut, NQ.mul ⟨67, 3⟩ r]) (sum [one, NQ.nsmul 2 mu, NQ.nsmul 8 l]) ||
  NQ.le (sum [one, NQ.mul ⟨469, 3⟩ r]) (sum [⟨7, 0⟩, NQ.nsmul 16 mu, NQ.mul ⟨1, 3⟩ l])

/-- The lower end of the exclusion of `x` lies below `prev`:
`1 + 7r/4 < prev + (h - 2) bm + 2l + 2μ + j l + k bm`. -/
def lowOK (L : Leaf) (x : Link) (prev : NQ) : Bool :=
  NQ.lt (NQ.add one (NQ.mul ⟨7, 3⟩ L.r))
    (sum [prev, NQ.nsmul (Nat.sub x.h 2) L.bm, NQ.nsmul 2 L.l, NQ.nsmul 2 mu, NQ.nsmul x.j L.l,
      NQ.nsmul x.k L.bm])

/-- The upper end of the exclusion of `x` lies above `x.s`:
`s + (h - 2) r + 2bp + 7r/4 + j r + k bp < 1 + 2μ`. -/
def highOK (L : Leaf) (x : Link) : Bool :=
  NQ.lt (sum [x.s, NQ.nsmul (Nat.sub x.h 2) L.r, NQ.nsmul 2 L.bp, NQ.mul ⟨7, 3⟩ L.r,
      NQ.nsmul x.j L.r, NQ.nsmul x.k L.bp])
    (NQ.add one (NQ.nsmul 2 mu))

/-- Check a chain from `prev` past the grid point `G`. -/
def linksOK (L : Leaf) (G : ℕ) : NQ → List Link → Bool
  | prev, [] => NQ.lt (grid G) prev
  | prev, x :: rest => Nat.ble 2 x.h && lowOK L x prev && highOK L x && linksOK L G x.s rest

/-- Check the chain of a component. -/
def compOK (L : Leaf) (C : Comp) : Bool := linksOK L C.G (grid C.g) C.links

/-- Component `i` contains `[low/4000, high/4000]`. -/
def inComp (L : Leaf) (i low high : ℕ) : Bool :=
  Nat.blt i L.comps.length && Nat.ble (L.comps.getD i ⟨0, 0, []⟩).g low &&
    Nat.ble high (L.comps.getD i ⟨0, 0, []⟩).G

/-- Check a removed range. -/
def rangeOK (L : Leaf) (R : Range) : Bool :=
  cond (Nat.beq R.u 0)
    (NQ.lt (NQ.nsmul 4000 L.bp) (NQ.ofNat R.lo) &&
      NQ.lt (NQ.add (grid (Nat.succ R.hi)) (NQ.nsmul 4 L.r)) cut)
    (inComp L R.comp (Nat.mul R.u R.lo) (Nat.mul R.u (Nat.succ R.hi)))

/-- Check a pair witness of the bins `e` and `i`. -/
def witOK (L : Leaf) (e i : ℕ) (w : Wit) : Bool :=
  inComp L w.comp (Nat.add (Nat.mul w.u e) (Nat.mul w.v i))
    (Nat.add (Nat.mul w.u (Nat.succ e)) (Nat.mul w.v (Nat.succ i)))

/-- Check the witnesses of the bin `i` against the earlier bins. -/
def witsOK (L : Leaf) (i : ℕ) : List ℕ → List Wit → Bool
  | [], [] => true
  | e :: es, w :: ws => witOK L e i w && witsOK L i es ws
  | _, _ => false

/-- Check a group after the bins `prev`, newest first. -/
def groupOK (L : Leaf) : List ℕ → List Entry → Bool
  | _, [] => true
  | prev, x :: rest => witsOK L x.bin prev x.wits && groupOK L (x.bin :: prev) rest

/-- The bits `lo..hi`. -/
def bits (lo hi : ℕ) : ℕ := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.succ hi) lo)) 1) lo

/-- The bins of the ranges and groups. -/
def mask (L : Leaf) : ℕ :=
  L.ranges.foldr (fun R m => Nat.lor (bits R.lo R.hi) m)
    (L.groups.foldr (fun G m => G.foldr (fun x m => Nat.lor (Nat.shiftLeft 1 x.bin) m) m) 0)

/-- The last bin `⌊4000 c⌋`. -/
def top : ℕ := 1218

/-- Check a covered leaf. -/
def coverOK (L : Leaf) : Bool :=
  (NQ.le L.bm (NQ.add mu (NQ.mul ⟨1, 7⟩ L.l)) ||
    NQ.le (NQ.add (NQ.nsmul 2 L.bm) (NQ.mul ⟨67, 3⟩ L.r)) (NQ.add one (NQ.nsmul 2 mu))) &&
  (NQ.le cut (NQ.add L.bp (NQ.nsmul 4 L.l)) ||
    NQ.le one (sum [NQ.nsmul 14 L.bp, NQ.nsmul 2 mu, NQ.mul ⟨1, 3⟩ L.l])) &&
  NQ.lt (NQ.ofNat L.imin) (NQ.nsmul 4000 L.l) &&
  L.comps.all (compOK L) && L.ranges.all (rangeOK L) && L.groups.all (groupOK L []) &&
  Nat.beq (Nat.land (bits L.imin top) (mask L)) (bits L.imin top) &&
  Nat.blt (Nat.mul 55 L.groups.length) 12000

/-- Check a leaf. -/
def leafOK (L : Leaf) : Bool := cond L.empty (emptyOK L.l L.r) (coverOK L)

/-- The leaves chain from `prev` to `high`. -/
def chainOK : NQ → NQ → List Leaf → Bool
  | prev, high, [] => NQ.le prev high && NQ.le high prev
  | prev, high, L :: rest =>
    NQ.le prev L.l && NQ.le L.l prev && NQ.le L.l L.r && chainOK L.r high rest

end Erdos361.Certificates.Row3Central
