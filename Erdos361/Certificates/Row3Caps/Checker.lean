module

public import Erdos361.Certificates.Kernel

/-! # The layer bounds of the power caps of row 3: the checker

The caps of range C of row 3 bound the window mass `Z_Y(t)` at arity `h` by
`β Y`: `β = 1/6, 37/250, 13/100, 23/200` at `h = 6, 7, 8, 9`, at least scale `a₀ = 1/25`. A
violation fixes an order `e` and a projection of `j > e β` labels, with `δ = j - e β`. A case
`(e, j)` holds a chain of segments from `a₀` to `c = 67/220`. Each segment ends at its `top`
and has a kind:

* `0`, the window: `top ≤ (1 + a₀)/h`, and the `j` labels of the projection count it;
* `1`, pair tails of depth `r` from `m` pairs: `1 ≤ m`, `2m ≤ r`, `2m(1 - 2δ) ≥ 1` and
  `δ + 1/h ≤ 1`; the height is `r((1 + a₀)/h + a₀ δ) - r a₀`, and the labels outside the
  `min(r, h)(j - 1) + 1` filled ones count it;
* `2`, tails avoiding the most deficient label, depth `r`: `2 ≤ r`, `2δ ≤ 1` and
  `r/h + (r - 1)δ ≤ r`; the height is `r(1 + a₀)/h + (r - 1)δ a₀ - r a₀`, and the labels outside
  `min(r, h)(j - 1)` count it.

A layer segment needs `top` plus its height at most `1`. The counts times the segment lengths
total at most `μ e` with `μ = 3/55`. The cases of an arity are exactly `expected h`: the
`(e, j)` with `e ≤ last h`, `e ∤ 60060`, `e β < j` and `h (j - 1) + gap ≤ e`, other than the
support cases `supports h`. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Caps

/-- One segment of a chain. -/
structure Seg where
  /-- The upper end of the segment. -/
  top : NQ
  /-- The kind: `0` the window, `1` pair tails, `2` tails avoiding the most deficient label. -/
  kind : ℕ
  /-- The depth of the tail. -/
  r : ℕ
  /-- The number of pairs of a pair tail. -/
  m : ℕ

/-- One case: an order, a projection size and its chain. -/
structure Case where
  /-- The order. -/
  e : ℕ
  /-- The number of labels of the projection. -/
  j : ℕ
  /-- The chain from `a₀` to `c`. -/
  segs : List Seg

/-- The least scale `a₀ = 1/25`. -/
def least : NQ := ⟨1, 24⟩

/-- The cutoff `c = 67/220`. -/
def cut : NQ := ⟨67, 219⟩

/-- The bound `μ = 3/55`. -/
def mu : NQ := ⟨3, 54⟩

/-- `1`. -/
def one : NQ := ⟨1, 0⟩

/-- The density `β` of the cap at arity `h`. -/
def beta : ℕ → NQ
  | 6 => ⟨1, 5⟩
  | 7 => ⟨37, 249⟩
  | 8 => ⟨13, 99⟩
  | _ => ⟨23, 199⟩

/-- The largest order of the cases at arity `h`. -/
def last : ℕ → ℕ
  | 6 => 45
  | 7 => 138
  | 8 => 124
  | _ => 199

/-- The `(e, j)` cases at arity `h` that are bounded by their supports. -/
def supports : ℕ → List (ℕ × ℕ)
  | 6 => [(9, 2), (16, 3), (17, 3), (23, 4), (27, 5), (29, 5)]
  | 7 => [(9, 2), (16, 3), (17, 3), (18, 3), (19, 3), (23, 4), (24, 4), (37, 6)]
  | 8 => [(19, 3), (23, 3)]
  | _ => [(8, 1), (16, 2), (17, 2), (25, 3), (29, 4), (38, 5), (47, 6), (56, 7)]

/-- The rank slack: `2`, or `3` and `4` at odd and even `e` when `h` is even. -/
def gap (h e : ℕ) : ℕ := cond (Nat.beq (Nat.mod h 2) 1) 2 (cond (Nat.beq (Nat.mod e 2) 1) 3 4)

/-- The conditions on a case `(e, j)` at arity `h`. -/
def admissible (h e j : ℕ) : Bool :=
  !(Nat.beq (Nat.mod 60060 e) 0) && NQ.lt (NQ.nsmul e (beta h)) (NQ.ofNat j) && Nat.ble 1 j &&
    Nat.ble (Nat.add (Nat.mul h (Nat.sub j 1)) (gap h e)) e && !((supports h).contains (e, j))

/-- The cases at arity `h`, in increasing order. -/
def expected (h : ℕ) : List (ℕ × ℕ) :=
  (List.range (Nat.succ (last h))).flatMap fun e =>
    ((List.range (Nat.succ e)).filter fun j => admissible h e j).map fun j => (e, j)

/-- The excess `δ = j - e β`, truncated at `0`. -/
def delta (h e j : ℕ) : NQ := NQ.tsub (NQ.ofNat j) (NQ.nsmul e (beta h))

/-- The window cutoff `(1 + a₀)/h`. -/
def window (h : ℕ) : NQ := NQ.divNat (NQ.add one least) h

/-- The validity of a pair tail of depth `r` from `m` pairs. -/
def pairOK (h e j r m : ℕ) : Bool :=
  Nat.ble 1 m && Nat.ble (Nat.mul 2 m) r &&
    NQ.le (NQ.add one (NQ.nsmul (Nat.mul 4 m) (delta h e j))) (NQ.ofNat (Nat.mul 2 m)) &&
    NQ.le (NQ.add (delta h e j) (NQ.divNat one h)) one

/-- The height of a pair tail of depth `r`. -/
def pairHeight (h e j r : ℕ) : NQ :=
  NQ.tsub (NQ.nsmul r (NQ.add (window h) (NQ.mul least (delta h e j)))) (NQ.nsmul r least)

/-- The validity of a tail of depth `r` avoiding the most deficient label. -/
def worstOK (h e j r : ℕ) : Bool :=
  Nat.ble 2 r && NQ.le (NQ.nsmul 2 (delta h e j)) one &&
    NQ.le (NQ.add (NQ.divNat (NQ.ofNat r) h) (NQ.nsmul (Nat.sub r 1) (delta h e j))) (NQ.ofNat r)

/-- The height of a tail of depth `r` avoiding the most deficient label. -/
def worstHeight (h e j r : ℕ) : NQ :=
  NQ.tsub (NQ.add (NQ.nsmul r (window h)) (NQ.nsmul (Nat.sub r 1) (NQ.mul (delta h e j) least)))
    (NQ.nsmul r least)

/-- The labels that count a segment. -/
def segCount (h e j : ℕ) (s : Seg) : ℕ :=
  match s.kind with
  | 0 => j
  | 1 => Nat.sub e (Nat.add (Nat.mul (Nat.min s.r h) (Nat.sub j 1)) 1)
  | _ => Nat.sub e (Nat.mul (Nat.min s.r h) (Nat.sub j 1))

/-- One segment after `prev`. -/
def segOK (h e j : ℕ) (prev : NQ) (s : Seg) : Bool :=
  NQ.le prev s.top &&
    match s.kind with
    | 0 => NQ.le s.top (window h)
    | 1 => pairOK h e j s.r s.m && NQ.le (NQ.add s.top (pairHeight h e j s.r)) one
    | 2 => worstOK h e j s.r && NQ.le (NQ.add s.top (worstHeight h e j s.r)) one
    | _ => false

/-- A chain from `prev` with the bound `total` so far. -/
def chainOK (h e j : ℕ) : NQ → NQ → List Seg → Bool
  | prev, total, [] => NQ.le prev cut && NQ.le cut prev && NQ.le total (NQ.nsmul e mu)
  | prev, total, s :: rest => segOK h e j prev s &&
      chainOK h e j s.top (NQ.add total (NQ.mul (NQ.tsub s.top prev) (NQ.ofNat (segCount h e j s))))
        rest

/-- A case at arity `h`. -/
def caseOK (h : ℕ) (c : Case) : Bool := chainOK h c.e c.j least (NQ.ofNat 0) c.segs

/-- The cases at arity `h` are exactly `expected h`, and each passes. -/
def arityOK (h : ℕ) (cases : List Case) : Bool :=
  (cases.map fun c => (c.e, c.j)) == expected h && cases.all (caseOK h)

end Erdos361.Certificates.Row3Caps
