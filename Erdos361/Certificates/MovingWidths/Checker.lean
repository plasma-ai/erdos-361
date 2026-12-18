module

public import Erdos361.Certificates.Kernel

/-!
# Label widths at a moving cutoff

A tripled core `C` of order `e` with omitted target `b` has tails of `k • C` from heights
`H_k(s)` that are affine in the cutoff `s`. Each nonzero label `r` of a support `E` has a width
capped by packing above a floor `v` for its first height, `s - v`, or, when `h r = b`, by the
symmetric window `max (s - 1/h) (1/h - v)`; the floor is a fixed affine bound or
`(1 - H_k(s))/h` from `h` copies of `r` completed by `k • C`. A word of labels gives the row
`Σ w ≤ |word| s - 1 + H_k(s)`, or `2 w_0 + Σ w ≤ |word| s - 1 + 2 H_1(s)` when it hits the
target. A cell on a cutoff piece `[s0, s1]` fixes one cap per label and at most one row with
multiplier `1 / divisor`, and asks that the weighted caps and row stay at most the benchmark at
both ends. With the cap branch fixed, each cap is convex in `s`, the row bound affine and the
benchmark affine, so the bound holds on the whole piece. An exact cell bounds the support of
its labels; otherwise caps enter through their positive parts, and the cell also bounds every
smaller support containing its word. A core certificate lists
cases, each a chain of cells over the cutoffs, and covers every support of eligible labels with
no two completing the target from `C`. The cutoff, heights and benchmark are parameters.
-/

@[expose] public section

namespace Erdos361.Certificates.MovingWidths

/-- An affine function `c0 + c1 * s` of the cutoff. -/
structure Affine where
  /-- The constant term. -/
  c0 : SQ
  /-- The coefficient of the cutoff. -/
  c1 : SQ

/-- The value at a cutoff. -/
def Affine.at (f : Affine) (s : NQ) : SQ :=
  SQ.add f.c0 (SQ.mul f.c1 (SQ.ofNQ s))

/-- The larger of two signed rationals. -/
def smax (x y : SQ) : SQ := cond (SQ.le x y) y x

/-- The order, heights, floor and benchmark shared by the cores of one order. -/
structure Setting where
  /-- The order of the quotient. -/
  order : ℕ
  /-- The tails of `k • C` start at the `k`-th entry, `k = 1, 2, …`. -/
  heights : List Affine
  /-- A lower bound for every first height. -/
  floor : Affine
  /-- An upper bound for the zero width. -/
  zeroCap : Affine
  /-- The benchmark for the total width. -/
  bench : Affine

/-- The tail height of `k • C`, for `1 ≤ k`. -/
def Setting.height (st : Setting) (k : ℕ) : Affine :=
  st.heights.getD (k - 1) ⟨SQ.ofNat 0, SQ.ofNat 0⟩

/-- Whether `r` is a sum of `k` residues of `C` modulo `e`. -/
def inMultiple (e : ℕ) (C : List ℕ) : ℕ → ℕ → Bool
  | 0, r => r % e == 0
  | k + 1, r => C.any fun c => inMultiple e C k ((r + e - c % e) % e)

/-- The residue completing `x` to the target `b` modulo `e`. -/
def comp (e b x : ℕ) : ℕ := (b + e - x % e) % e

/-- A floor for a first height: the setting's floor, or `(1 - H_k)/h` from `h` copies of the
label completed by `k • C`. -/
def floorAt (st : Setting) : Option (ℕ × ℕ) → NQ → SQ
  | none, s => st.floor.at s
  | some (h, k), s => SQ.divNat (SQ.sub (SQ.ofNat 1) ((st.height k).at s)) h

/-- The floor is the setting's, or `h ≥ 1` copies of `r` are completed by `k • C`. -/
def floorOK (st : Setting) (b : ℕ) (C : List ℕ) (r : ℕ) : Option (ℕ × ℕ) → Bool
  | none => true
  | some (h, k) => Nat.ble 1 h && Nat.ble 1 k && Nat.ble k st.heights.length &&
      inMultiple st.order C k (comp st.order b (h * r))

/-- The cap of one label: packing above a floor, or the symmetric window of a pure arity. -/
inductive Cap
  | packing (floor : Option (ℕ × ℕ))
  | symmetric (arity : ℕ) (floor : Option (ℕ × ℕ))

/-- The value of a cap at a cutoff. -/
def capAt (st : Setting) : Cap → NQ → SQ
  | .packing f, s => SQ.sub (SQ.ofNQ s) (floorAt st f s)
  | .symmetric h f, s => smax (SQ.sub (SQ.ofNQ s) (SQ.divNat (SQ.ofNat 1) h))
      (SQ.sub (SQ.divNat (SQ.ofNat 1) h) (floorAt st f s))

/-- The cap is available at the label `r`. -/
def capOK (st : Setting) (b : ℕ) (C : List ℕ) (r : ℕ) : Cap → Bool
  | .packing f => floorOK st b C r f
  | .symmetric h f => Nat.ble 2 h && h * r % st.order == b % st.order && floorOK st b C r f

/-- A word row: its letters, whether it hits the target, and the tail completing it. -/
structure WordRow where
  /-- The nonzero labels of the word, with multiplicity. -/
  word : List ℕ
  /-- Whether the word hits the target, charging twice the zero width. -/
  receiver : Bool
  /-- The `k` with the complement of the word in `k • C`. -/
  tail : ℕ

/-- The coefficient of a width in the row. -/
def WordRow.coeff (w : WordRow) (i : ℕ) : ℕ :=
  w.word.count i + cond (w.receiver && i == 0) 2 0

/-- The right side of the row at a cutoff. -/
def WordRow.bound (st : Setting) (w : WordRow) (s : NQ) : SQ :=
  SQ.add (SQ.sub (SQ.mul (SQ.ofNat w.word.length) (SQ.ofNQ s)) (SQ.ofNat 1))
    (cond w.receiver (SQ.nsmul 2 ((st.height 1).at s)) ((st.height w.tail).at s))

/-- The row is available: a nonempty word hits the target or is completed by its tail. -/
def WordRow.valid (st : Setting) (b : ℕ) (C : List ℕ) (w : WordRow) : Bool :=
  !w.word.isEmpty && cond w.receiver (w.word.sum % st.order == b % st.order)
    (Nat.ble 1 w.tail && Nat.ble w.tail st.heights.length &&
      inMultiple st.order C w.tail (comp st.order b w.word.sum))

/-- A cutoff piece with one cap per label and at most one word row. -/
structure Cell where
  /-- The least cutoff. -/
  s0 : NQ
  /-- The greatest cutoff. -/
  s1 : NQ
  /-- The labels with their caps. -/
  caps : List (ℕ × Cap)
  /-- The word row, if any. -/
  row : Option WordRow
  /-- The row's multiplier is `1 / divisor`; one without a row. -/
  divisor : ℕ
  /-- Whether the support is exactly the labels, so that caps enter as they are; otherwise
  they enter through their positive parts and the cell bounds every support inside its labels. -/
  exact : Bool

/-- The coefficient of a width in the cell's row. -/
def Cell.coeff (c : Cell) (i : ℕ) : ℕ :=
  match c.row with
  | none => 0
  | some w => w.coeff i

/-- The right side of the cell's row at a cutoff, zero without a row. -/
def Cell.rowAt (st : Setting) (c : Cell) (s : NQ) : SQ :=
  match c.row with
  | none => SQ.ofNat 0
  | some w => w.bound st s

/-- A cap as it enters the load: itself in an exact cell, its positive part otherwise. -/
def Cell.part (c : Cell) (v : SQ) : SQ := cond c.exact v (SQ.max0 v)

/-- The weighted caps and row at a cutoff. -/
def Cell.load (st : Setting) (c : Cell) (s : NQ) : SQ :=
  SQ.add (c.rowAt st s) (SQ.add (SQ.nsmul (c.divisor - c.coeff 0) (st.zeroCap.at s))
    (c.caps.foldr (fun x acc =>
      SQ.add (SQ.nsmul (c.divisor - c.coeff x.1) (c.part (capAt st x.2 s))) acc) (SQ.ofNat 0)))

/-- The labels are distinct nonzero residues with available caps, the row is available, and
the load is at most the scaled benchmark at both ends. -/
def cellOK (st : Setting) (b : ℕ) (C : List ℕ) (c : Cell) : Bool :=
  NQ.le c.s0 c.s1 && Nat.blt 0 c.divisor && decide (c.caps.map Prod.fst).Nodup &&
  c.caps.all (fun x => Nat.blt 0 x.1 && Nat.blt x.1 st.order && capOK st b C x.1 x.2) &&
  (match c.row with
    | none => true
    | some w => w.valid st b C) &&
  SQ.le (c.load st c.s0) (SQ.nsmul c.divisor (st.bench.at c.s0)) &&
  SQ.le (c.load st c.s1) (SQ.nsmul c.divisor (st.bench.at c.s1))

/-- The cell's labels contain the support, equal it if the cell is exact, and its word lies in
the support. -/
def Cell.covers (c : Cell) (E : List ℕ) : Bool :=
  E.all (fun r => (c.caps.map Prod.fst).contains r) &&
    (!c.exact || (c.caps.map Prod.fst).all E.contains) &&
    match c.row with
    | none => true
    | some w => w.word.all E.contains

/-- Cells cover the cutoffs from `reach` to `finish`, each starting by the reach of the
earlier ones. -/
def chainFrom (finish : NQ) : List Cell → NQ → Bool
  | [], reach => NQ.le finish reach
  | c :: cs, reach => NQ.le c.s0 reach && chainFrom finish cs (NQ.max reach c.s1)

/-- Cells cover the cutoffs `[start, finish]`. -/
def chainOK (start finish : NQ) : List Cell → Bool
  | [] => false
  | c :: cs => NQ.le c.s0 start && chainFrom finish cs c.s1

/-- The nonzero labels whose complement avoids `2 • C`. -/
def eligible (e b : ℕ) (C : List ℕ) : List ℕ :=
  (List.range' 1 (e - 1)).filter fun r => !inMultiple e C 2 (comp e b r)

/-- No two labels of the support, equal or not, are completed by `C`. -/
def pairFree (e b : ℕ) (C : List ℕ) (E : List ℕ) : Bool :=
  E.all fun r => E.all fun t => !inMultiple e C 1 (comp e b (r + t))

/-- A core with the cases that cover its supports. -/
structure CoreCert where
  /-- The omitted target. -/
  target : ℕ
  /-- The core residues, including zero. -/
  support : List ℕ
  /-- Each case is a chain of cells over the cutoffs. -/
  cases : List (List Cell)

/-- Every case is checked and chains over `[start, finish]`, and every pair-free support of
eligible labels is covered by the cells of some case. -/
def coreOK (st : Setting) (start finish : NQ) (K : CoreCert) : Bool :=
  Nat.blt 0 st.order && Nat.ble 2 st.heights.length &&
  K.cases.all (fun cs => cs.all (cellOK st K.target K.support) && chainOK start finish cs) &&
  ((eligible st.order K.target K.support).sublists.filter
    (pairFree st.order K.target K.support)).all fun E =>
      K.cases.any fun cs => cs.all fun c => c.covers E

end Erdos361.Certificates.MovingWidths
