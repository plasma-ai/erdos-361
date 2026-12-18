module

public import Erdos361.Certificates.Row3Caps.Checker

/-! # The support cases of the power caps of row 3: the checker

The caps of range C of row 3 bound `Z_Y(t)` at arity `h` by `β Y`, at least
scale `a₀ = 1/25`. `Row3Caps` bounds every case `(e, j)` of a violation by
layers except the support cases `Row3Caps.supports`. This checker bounds those by their supports.

A case records the arity `h`, the order `e`, the size `j` of the projection `B ∋ 0` and the
normalized targets: every nonzero multiple of `gcd(e, 60060)` below `e` is a unit times one of
them (`normalOK`). A support at a target `b` is a decreasing list of `j - 1` nonzero labels whose
`h`-fold sum with `0` misses `b`. The supports are searched by their least label, in chunks of
least labels that cover `1, …, e - 1` at each target (`extend`, `chunkOK`); each chunk is checked
in its own theorem. Sets of residues are bit masks of the
residues `0, …, e - 1`.

A support `L = 0 :: labels` is either a subgroup (`closed`), whose growth `2 j ≤ |2 B| + 1` fails
for `j ≥ 2`, or has, for each label `w` of `L` taken as the label with the most holes, a width
witness for each nonzero label `ℓ`. A level `(kind, r, k)` is a tail filled from a height `H` at
`Y = a₀`:

* `0`, pair tails: `r B`, from `k` pairs;
* `1`, tails avoiding `w`: `r B` without `r w`;
* `2`, tails of `k` good pairs: `k (B - w) + (r - k) B`;
* `3`, class tails: `(B - w) + (r - 1) B`.

A witness `(level, q, sym)` floors `ℓ` by its base (`a₀` in `B`, `(1 + a₀)/h` outside it) and,
when `q ≥ 1` and `b - q ℓ` lies in the level's set, by `(1 - H)/q`. Its width is `(c - floor)₊`,
or `max((c - 1/sym)₊, (1/sym - floor)₊)` when `sym ≥ 2` copies of `ℓ` hit `b`. The widths and the
zero label's `c - a₀` total at most `μ e`, with `c = 67/220` and `μ = 3/55`. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Supports

open Row3Caps (least cut mu one delta window)

/-- A tail level: its kind, depth and pair count. -/
structure Level where
  /-- `0` pair tails, `1` tails avoiding `w`, `2` tails of good pairs, `3` class tails. -/
  kind : ℕ
  /-- The depth. -/
  r : ℕ
  /-- The number of pairs of kinds `0` and `2`. -/
  k : ℕ

/-- A width witness of one nonzero label. -/
structure Witness where
  /-- The level whose tail floors the label. -/
  lv : Level
  /-- The copies of the label complemented by the tail, or `0` for the base floor. -/
  q : ℕ
  /-- The arity of the symmetric bound, or `0` for packing. -/
  sym : ℕ

/-- One support. -/
structure Support where
  /-- The nonzero labels, in decreasing order. -/
  labels : List ℕ
  /-- The witnesses of the labels `1, …, e - 1` for each `w` of `0 :: labels`, or none for a
  subgroup. -/
  rows : List (List Witness)

/-- The supports at one target whose least labels lie in `lo, …, lo + n - 1`. -/
structure Chunk where
  /-- The normalized target. -/
  target : ℕ
  /-- The first least label. -/
  lo : ℕ
  /-- The number of least labels. -/
  n : ℕ
  /-- The supports. -/
  supports : List Support

/-- One support case. -/
structure Case where
  /-- The arity. -/
  h : ℕ
  /-- The order. -/
  e : ℕ
  /-- The number of labels of the projection. -/
  j : ℕ
  /-- The normalized targets. -/
  targets : List ℕ
  /-- The chunks of supports. -/
  chunks : List Chunk

/-- The cyclic rotation of the first `e` bits of `m` by `r < e`. -/
def rot (e r m : ℕ) : ℕ := Nat.mod (Nat.lor (Nat.shiftLeft m r) (Nat.shiftRight m (Nat.sub e r)))
  (Nat.pow 2 e)

/-- The mask of the sums of a residue of `m` and a label of `xs`. -/
def shiftUnion (e m : ℕ) (xs : List ℕ) : ℕ := xs.foldr (fun r acc => Nat.lor (rot e r m) acc) 0

/-- The mask of the sums of a residue of `m` and `k` labels of `xs`. -/
def powerFrom (e m : ℕ) (xs : List ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => shiftUnion e (powerFrom e m xs k) xs

/-- The validity of a level for the case `(h, e, j)`. -/
def valid (h e j : ℕ) (lv : Level) : Bool :=
  match lv.kind with
  | 0 => Row3Caps.pairOK h e j lv.r lv.k
  | 1 => Row3Caps.worstOK h e j lv.r
  | 2 => Nat.ble 1 lv.k && Nat.ble (Nat.mul 2 lv.k) lv.r &&
      NQ.le (NQ.add one (NQ.nsmul (Nat.mul 2 lv.k) (delta h e j))) (NQ.ofNat (Nat.mul 2 lv.k)) &&
      NQ.le (NQ.add (NQ.divNat (NQ.ofNat lv.r) h) (NQ.nsmul (Nat.sub lv.r lv.k) (delta h e j)))
        (NQ.ofNat lv.r)
  | 3 => Nat.ble 2 lv.r && NQ.le (delta h e j) one &&
      NQ.le (NQ.add (NQ.add (NQ.divNat (NQ.ofNat lv.r) h)
        (NQ.nsmul (Nat.sub lv.r 1) (delta h e j))) one) (NQ.ofNat lv.r)
  | _ => false

/-- The height of a level at `Y = a₀`. -/
def height (h e j : ℕ) (lv : Level) : NQ :=
  match lv.kind with
  | 0 => Row3Caps.pairHeight h e j lv.r
  | 1 => Row3Caps.worstHeight h e j lv.r
  | 2 => NQ.tsub (NQ.add (NQ.nsmul lv.r (window h))
      (NQ.nsmul (Nat.sub lv.r lv.k) (NQ.mul (delta h e j) least))) (NQ.nsmul lv.r least)
  | _ => NQ.tsub (NQ.add (NQ.nsmul lv.r (window h))
      (NQ.nsmul (Nat.sub lv.r 1) (NQ.mul (delta h e j) least))) (NQ.nsmul (Nat.sub lv.r 1) least)

/-- The residue `x` lies in the set of a level, for the support `L` and the label `w`. -/
def levelHas (e w x : ℕ) (L : List ℕ) (lv : Level) : Bool :=
  match lv.kind with
  | 0 => Nat.testBit (powerFrom e 1 L lv.r) x
  | 1 => Nat.testBit (powerFrom e 1 L lv.r) x && !(Nat.beq x (Nat.mod (Nat.mul lv.r w) e))
  | 2 => Nat.testBit (powerFrom e (powerFrom e 1 L (Nat.sub lv.r lv.k)) (L.erase w) lv.k) x
  | _ => Nat.testBit (powerFrom e (powerFrom e 1 L (Nat.sub lv.r 1)) (L.erase w) 1) x

/-- The base floor of a label: `a₀` in the support, the window `(1 + a₀)/h` outside it. -/
def base (h : ℕ) (L : List ℕ) (ℓ : ℕ) : NQ := cond (L.contains ℓ) least (window h)

/-- The validity of a witness of the label `ℓ` at the target `b`. -/
def witnessOK (h e j b w : ℕ) (L : List ℕ) (ℓ : ℕ) (c : Witness) : Bool :=
  (Nat.beq c.q 0 || (Nat.ble 1 c.q && valid h e j c.lv &&
    levelHas e w (Nat.mod (Nat.add b (Nat.mul c.q (Nat.sub e ℓ))) e) L c.lv)) &&
  (Nat.beq c.sym 0 || (Nat.ble 2 c.sym && Nat.beq (Nat.mod (Nat.mul c.sym ℓ) e) b))

/-- The floor of a witness. -/
def floorValue (h e j : ℕ) (L : List ℕ) (ℓ : ℕ) (c : Witness) : NQ :=
  cond (Nat.beq c.q 0) (base h L ℓ)
    (NQ.max (base h L ℓ) (NQ.divNat (NQ.tsub one (height h e j c.lv)) c.q))

/-- The width of a witness. -/
def width (h e j : ℕ) (L : List ℕ) (ℓ : ℕ) (c : Witness) : NQ :=
  cond (Nat.beq c.sym 0) (NQ.tsub cut (floorValue h e j L ℓ c))
    (NQ.max (NQ.tsub cut (NQ.ofFrac 1 c.sym)) (NQ.tsub (NQ.ofFrac 1 c.sym) (floorValue h e j L ℓ c)))

/-- The sum of the widths of the labels from `ℓ` on. -/
def widthSum (h e j : ℕ) (L : List ℕ) : ℕ → List Witness → NQ
  | _, [] => NQ.ofNat 0
  | ℓ, c :: cs => NQ.add (width h e j L ℓ c) (widthSum h e j L (Nat.succ ℓ) cs)

/-- The witnesses of the labels from `ℓ` on are valid. -/
def witnessesOK (h e j b w : ℕ) (L : List ℕ) : ℕ → List Witness → Bool
  | _, [] => true
  | ℓ, c :: cs => witnessOK h e j b w L ℓ c && witnessesOK h e j b w L (Nat.succ ℓ) cs

/-- The row of one label `w`: one valid witness per nonzero label, and the total. -/
def rowOK (h e j b w : ℕ) (L : List ℕ) (cs : List Witness) : Bool :=
  Nat.beq cs.length (Nat.sub e 1) && witnessesOK h e j b w L 1 cs &&
    NQ.le (NQ.add (NQ.tsub cut least) (widthSum h e j L 1 cs)) (NQ.nsmul e mu)

/-- One row per label of `ws`. -/
def rowsOK (h e j b : ℕ) (L : List ℕ) : List ℕ → List (List Witness) → Bool
  | [], [] => true
  | w :: ws, cs :: rows => rowOK h e j b w L cs && rowsOK h e j b L ws rows
  | _, _ => false

/-- The labels of `L` are closed under addition modulo `e`. -/
def closed (e : ℕ) (L : List ℕ) : Bool :=
  L.all fun x => L.all fun y => L.contains (Nat.mod (Nat.add x y) e)

/-- One support at the target `b`: a subgroup of at least two labels, or one row per label. -/
def supportOK (h e j b : ℕ) (s : Support) : Bool :=
  (Nat.ble 2 j && closed e (0 :: s.labels)) || rowsOK h e j b (0 :: s.labels) (0 :: s.labels) s.rows

/-- The `h`-fold sums of `0 :: xs` miss `b`. -/
def misses (h e b : ℕ) (xs : List ℕ) : Bool := !(Nat.testBit (powerFrom e 1 (0 :: xs) h) b)

/-- The extensions of the decreasing list `xs` by `k` larger labels below `e` such that every
partial list misses `b`. -/
def extend (h e b : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, xs => [xs]
  | k + 1, xs => (List.range' (Nat.succ (xs.headD 0)) (Nat.sub e (Nat.succ (xs.headD 0)))).flatMap
      fun x => cond (misses h e b (x :: xs)) (extend h e b k (x :: xs)) []

/-- A chunk: every support at its target with its least label in range is listed, and every
listed support is valid. -/
def chunkOK (h e j : ℕ) (c : Chunk) : Bool :=
  (List.range' c.lo c.n).all (fun x => !(misses h e c.target [x]) ||
    (extend h e c.target (Nat.sub j 2) [x]).all fun xs => c.supports.any fun s => s.labels == xs) &&
    c.supports.all (supportOK h e j c.target)

/-- Every nonzero multiple of `gcd(e, 60060)` below `e` is a unit times a target. -/
def normalOK (e : ℕ) (targets : List ℕ) : Bool :=
  (List.range' 1 (Nat.sub e 1)).all fun b =>
    !(Nat.beq (Nat.mod b (Nat.gcd 60060 e)) 0) || (List.range e).any fun u =>
      Nat.beq (Nat.gcd u e) 1 && targets.contains (Nat.mod (Nat.mul u b) e)

/-- One case: at least two labels, the normalization, and chunks that cover the least labels
`1, …, e - 1` at each target. The chunks are checked by `chunkOK`. -/
def caseOK (c : Case) : Bool :=
  Nat.ble 2 c.j && normalOK c.e c.targets &&
    c.targets.all fun b => (List.range' 1 (Nat.sub c.e 1)).all fun x => c.chunks.any fun k =>
      Nat.beq k.target b && Nat.ble k.lo x && Nat.blt x (Nat.add k.lo k.n)

/-- The support cases of `Row3Caps.supports` other than `(9, 8, 1)`, as `(h, e, j)`. -/
def keys : List (ℕ × ℕ × ℕ) :=
  ([6, 7, 8, 9].flatMap fun h => (Row3Caps.supports h).map fun (e, j) => (h, e, j)).filter
    fun k => !(k == (9, 8, 1))

end Erdos361.Certificates.Row3Supports
