module

public import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.SmallScale.Rows

/-!
# Kernel checker for the small-scale cells

A `Cell` is one closed cell `[l, r]` of the certificate: its endpoints as fractions, its
number of bins, and named rows, each with a positive multiplier `a / scale` and a claimed
upper bound `β / unit` for its right side. `checkCell` tests that every row is admissible,
recomputes each right side from the row's name and tests that it is at most the claimed
bound, and tests that every bin receives load at least one and that the claimed bounds
cost at most `B`.

A right side is a maximum over the quotient orders. A `CapEntry` lists, for one choice of
slot multiplicities and inclusion count, the ranks at the orders with a conductor bound
and an upper bound for the normalized ranks at the other orders. `entryOK` recomputes an
entry; `checkCell` only looks entries up, so each rank is computed once for all cells.

The definitions under `Kernel` copy those of `Rows` on `NQ`, for evaluation by the kernel.
They test upper bounds, so a maximum is bounded term by term, and a term with a fee is
first compared with the bound without the fee.
-/

@[expose] public section

namespace Erdos361.Certificates.SmallScale

/-- The ranks of words with `h` and `k` slots and inclusion count `inclusion` (capped at
`k`), at every quotient order. -/
structure CapEntry where
  /-- The slots of the long prefix. -/
  h : ℕ
  /-- The slots of the short prefix. -/
  k : ℕ
  /-- The inclusion count, at most `k`. -/
  inclusion : ℕ
  /-- An upper bound for the normalized ranks at the orders without a conductor bound. -/
  best : NQ
  /-- The ranks at the orders of `conductorTable`, in its order. -/
  ranks : List ℕ

/-- One closed cell of the certificate. -/
structure Cell where
  /-- The left endpoint, as numerator and denominator. -/
  lo : ℕ × ℕ
  /-- The right endpoint, as numerator and denominator. -/
  hi : ℕ × ℕ
  /-- The number of bins `⌈S/l⌉`. -/
  bins : ℕ
  /-- The common denominator of the multipliers. -/
  scale : ℕ
  /-- The common denominator of the claimed bounds. -/
  unit : ℕ
  /-- The rows, each with the numerators of its multiplier and of its claimed bound. -/
  rows : List (Row × ℕ × ℕ)

namespace Cell

/-- The left endpoint of a cell. -/
def left (c : Cell) : ℚ := c.lo.1 / c.lo.2

/-- The right endpoint of a cell. -/
def right (c : Cell) : ℚ := c.hi.1 / c.hi.2

end Cell

namespace Kernel

/-- `S = 7/30`. -/
def anchor : NQ := ⟨7, 29⟩

/-- Zero. -/
def zero : NQ := ⟨0, 0⟩

/-- One. -/
def one : NQ := ⟨1, 0⟩

/-- One half. -/
def half : NQ := ⟨1, 1⟩

/-- One quarter. -/
def quarter : NQ := ⟨1, 3⟩

/-- The conductor bounds of `SmallScale.conductorTable`. -/
def conductorTable : List (ℕ × NQ) :=
  [(8, ⟨1, 3⟩), (9, ⟨7, 24⟩), (16, ⟨7, 29⟩), (17, ⟨1, 4⟩), (18, ⟨7, 29⟩), (19, ⟨1, 4⟩),
    (23, ⟨29, 149⟩), (24, ⟨1, 7⟩), (25, ⟨7, 29⟩), (27, ⟨7, 29⟩), (29, ⟨32, 164⟩),
    (31, ⟨4, 20⟩), (37, ⟨7, 36⟩), (41, ⟨13, 68⟩), (43, ⟨18, 94⟩), (47, ⟨16, 84⟩)]

/-- `List.lookup` on `Nat.beq`. -/
def lookup (e : ℕ) : List (ℕ × NQ) → Option NQ
  | [] => none
  | p :: t => cond (Nat.beq e p.1) (some p.2) (lookup e t)

/-- The conductor bound of an order. -/
def conductor (e : ℕ) : Option NQ := lookup e conductorTable

/-- `SmallScale.gainOne`, for a positive period `y`. -/
def gainOne (w y c : NQ) : NQ :=
  cond (NQ.le (NQ.nsmul 2 w) (NQ.add c y)) half
    (NQ.min quarter (NQ.div (NQ.tsub (NQ.add (NQ.nsmul 2 y) c) (NQ.nsmul 2 w)) (NQ.nsmul 2 y)))

/-- `SmallScale.gainPair`, for a positive period `y`. -/
def gainPair (u v y c : NQ) : NQ :=
  cond (NQ.le (NQ.add u v) (NQ.add c y)) one
    (NQ.min half (NQ.div (NQ.tsub (NQ.add (NQ.nsmul 2 y) c) (NQ.add u v)) y))

/-- `SmallScale.gain`. -/
def gain (u v y : NQ) (h k : ℕ) (c : NQ) : NQ :=
  cond (Nat.beq k 0) (NQ.nsmul h (gainOne u y c))
    (NQ.max (NQ.add (NQ.nsmul h (gainOne u y c)) (NQ.nsmul k (gainOne v y c)))
      (NQ.nsmul (min h k) (gainPair u v y c)))

/-- `rank / e ≤ T`. -/
def rankLE (rank e : ℕ) (T : NQ) : Bool := NQ.le (NQ.ofNat rank) (NQ.nsmul e T)

/-- `rank / e - fee / e ≤ T`. -/
def termLE (rank e : ℕ) (fee T : NQ) : Bool :=
  NQ.le (NQ.ofNat rank) (NQ.add (NQ.nsmul e T) fee)

/-- Every order of a conductor list, with its listed rank, has term at most `T`. -/
def conductorsLE (u v y : NQ) (h k : ℕ) (T : NQ) : List (ℕ × NQ) → List ℕ → Bool
  | [], [] => true
  | p :: ps, rank :: ranks =>
    (rankLE rank p.1 T || termLE rank p.1 (gain u v y h k p.2) T) &&
      conductorsLE u v y h k T ps ranks
  | _, _ => false

/-- The ordinary rank at four and four slots in an order with a literal exclusion. -/
def literalRank (e : ℕ) : ℕ := 8 + 4 * ((e - 2 - fixedLabels e 4 4) / 4)

/-- The literal orders that do not divide the period, listed. -/
def literalOrders : List ℕ := [8, 16, 24, 32, 36, 40]

/-- Every literal order has term at most `T`. -/
def literalsLE (u v y T : NQ) : List ℕ → Bool
  | [] => true
  | e :: es =>
    (rankLE (literalRank e) e T ||
      termLE (literalRank e) e
        (match conductor e with
          | some c => gain u v y 4 4 c
          | none => zero) T) &&
      literalsLE u v y T es

/-- The entry of a table for `h` and `k` slots and inclusion count `I`. -/
def find (h k I : ℕ) : List CapEntry → Option CapEntry
  | [] => none
  | x :: xs =>
    cond (Nat.beq x.h h && Nat.beq x.k k && Nat.beq x.inclusion I) (some x) (find h k I xs)

/-- `allowed u v y h k I ≤ T`, from the table entry of `h`, `k` and `min I k`. -/
def capLE (table : List CapEntry) (u v y : NQ) (h k I : ℕ) (T : NQ) : Bool :=
  match find h k (min I k) table with
  | some x =>
    NQ.le ⟨Nat.add 142 (Nat.add h k), 143⟩ T && NQ.le x.best T &&
      conductorsLE u v y h k T conductorTable x.ranks &&
      (!(Nat.beq h 4 && Nat.beq k 4) || literalsLE u v y T literalOrders)
  | none => false

/-- `SmallScale.height`, truncated at zero. -/
def height (l : NQ) (i : ℕ) : NQ := NQ.tsub anchor (NQ.nsmul i l)

/-- `SmallScale.inclusion`. -/
def inclusion (l r : NQ) (i j : ℕ) : ℕ :=
  max 1 (NQ.floorNat (NQ.div (NQ.tsub anchor (NQ.nsmul i r)) (height l j)))

/-- `Row.Admissible`, decided. -/
def admissible (l : NQ) (N : ℕ) : Row → Bool
  | .site i => Nat.blt i N
  | .mono i => Nat.blt (Nat.succ i) N
  | .pure i h => Nat.blt i N && Nat.ble 1 h && NQ.lt (NQ.nsmul h (height l i)) (NQ.add one l)
  | .pair i j h k =>
    Nat.blt i j && Nat.blt j N && Nat.ble 1 h && Nat.ble 1 k &&
      NQ.lt (NQ.add (NQ.nsmul h (height l i)) (NQ.nsmul k (height l j))) (NQ.add one l)

/-- `row.bound l r ≤ b`. -/
def boundLE (table : List CapEntry) (l r b : NQ) : Row → Bool
  | .site i => NQ.le r b || NQ.le (height l i) b
  | .mono _ => true
  | .pure i h => capLE table (height l i) zero l h 0 0 (NQ.div (NQ.nsmul h b) r)
  | .pair i j h k =>
    capLE table (height l i) (height l j) l h k (inclusion l r i j) (NQ.div b r)

/-- The positive part of `Row.coeff`. -/
def posCoeff : Row → ℕ → ℕ
  | .site i, t => cond (Nat.beq t i) 1 0
  | .mono i, t => cond (Nat.beq t (Nat.succ i)) 1 0
  | .pure i _, t => cond (Nat.beq t i) 1 0
  | .pair i j h k, t => Nat.add (cond (Nat.beq t i) h 0) (cond (Nat.beq t j) k 0)

/-- The negative part of `Row.coeff`. -/
def negCoeff : Row → ℕ → ℕ
  | .mono i, t => cond (Nat.beq t i) 1 0
  | _, _ => 0

/-- The positive load of bin `t`, scaled by the common denominator. -/
def posLoad (t : ℕ) : List (Row × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.1 (posCoeff p.1 t)) (posLoad t ps)

/-- The negative load of bin `t`, scaled by the common denominator. -/
def negLoad (t : ℕ) : List (Row × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.1 (negCoeff p.1 t)) (negLoad t ps)

/-- Every bin below `n` receives load at least `scale`. -/
def loadsOK (rows : List (Row × ℕ × ℕ)) (scale : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => Nat.ble (Nat.add scale (negLoad t rows)) (posLoad t rows) && loadsOK rows scale t

/-- The total of the claimed bounds, scaled by both common denominators. -/
def cost : List (Row × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.1 p.2.2) (cost ps)

end Kernel

/-- An entry of the rank table is correct: its ranks are those of `rankBound`, and `best`
bounds the normalized ranks at the orders without a conductor bound. -/
def entryOK (x : CapEntry) : Bool :=
  orders.all (fun e => (Kernel.conductor e).isSome ||
    NQ.le (NQ.divNat (NQ.ofNat (rankBound e x.h x.k x.inclusion)) e) x.best) &&
    decide (x.ranks = Kernel.conductorTable.map (fun p => rankBound p.1 x.h x.k x.inclusion))

/-- The test of one cell: valid endpoints and bin count, positive admissible multipliers,
right sides at most their claimed bounds, load at least one on every bin, and claimed cost
at most `B`. -/
def checkCell (table : List CapEntry) (c : Cell) : Bool :=
  let l := NQ.ofFrac c.lo.1 c.lo.2
  let r := NQ.ofFrac c.hi.1 c.hi.2
  Nat.blt 0 c.lo.1 && Nat.blt 0 c.lo.2 && Nat.blt 0 c.hi.2 && Nat.blt 0 c.scale &&
    Nat.blt 0 c.unit && NQ.lt l r && NQ.le Kernel.anchor (NQ.nsmul c.bins l) &&
    NQ.lt (NQ.nsmul (Nat.sub c.bins 1) l) Kernel.anchor &&
    NQ.le (NQ.nsmul (Nat.sub c.bins 1) r) Kernel.anchor &&
    c.rows.all (fun p => Nat.blt 0 p.2.1 && Kernel.admissible l c.bins p.1 &&
      Kernel.boundLE table l r (NQ.ofFrac p.2.2 c.unit) p.1) &&
    Kernel.loadsOK c.rows c.scale c.bins &&
    Nat.ble (Nat.mul 30 (Kernel.cost c.rows)) (Nat.mul c.scale c.unit)

/-- The cells `cs` tile the interval from `start` to `finish`, both given as numerator and
denominator: the first cell begins at `start`, each later cell begins where the one before
it ends, and the last cell ends at `finish`. -/
def chainOK (start : ℕ × ℕ) (cs : List Cell) (finish : ℕ × ℕ) : Bool :=
  match cs with
  | [] => false
  | c :: rest =>
    Nat.beq c.lo.1 start.1 && Nat.beq c.lo.2 start.2 &&
      match rest with
      | [] => Nat.beq c.hi.1 finish.1 && Nat.beq c.hi.2 finish.2
      | _ :: _ => chainOK c.hi rest finish

end Erdos361.Certificates.SmallScale
