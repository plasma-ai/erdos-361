module

public import Erdos361.Certificates.SmallScale.Rows

/-!
# Row inequalities of the small-scale cells from `1/250`

For the minimum scales `[1/250, 11/1000]` of row 0, let `S = 7/30` and `B = 1/30`. For a least
positive member of scale `a` in a closed cell `[l, r]`, the prefix of length `S` splits into
`N = ⌈S/l⌉ - 1` bins `(S - (i + 1) a, S - i a]`, and `m i` is the limiting normalized mass of
bin `i`. Write `W p i` for the sum of the `p` bins from `i`: the window of the padding period
`p a` through `S - i a`. Five families of linear inequalities bound the masses:

* the site bound `m i ≤ min r (S - (i + 1) l)`;
* monotonicity `m (i + 1) ≤ m i`;
* the pure word bound `W p i ≤ p r · wordCap / h`, for `h` slots of prefix `i`;
* the physical word bound for eight slots of prefix `i`, `W p i ≤ p r · wordCap / 8` with the
  orders `19`, `36` and `43` left out, or `W p i ≤ physTerm` at one of these orders;
* the pair word bound `h W p i + k W p j ≤ p r · wordCap`, for `h` slots of prefix `i` and `k`
  of the shorter prefix `j`.

Each word fits its budget `h (S - i l) + k (S - j l) < 1 + p l`. `wordCap` is the largest
normalized rank of the word over the quotient orders from a floor, after the hole fees at the
orders with a conductor bound. The floor is `8`, or `64` for four or more slots of
the full prefix at a period of at most four minima. The ranks are those of
`rankBound`, with two changes: four and four slots keep the ordinary rank at every order, and
six or more slots of one prefix leave a single label at order `9`, since every nonzero label
reaches both targets `3` and `6` in at most six copies.

At a physical order `e` of eight slots with its largest rank `ρ`, nine copies of the labels
reach the target. If the occupied fibers of the window
miss fewer than half a fiber, two of them fill a tail of their label from the height of their
holes, and the target is then reached below `n` unless `e W ≤ t + (ρ - 1) y - 1/9`. Otherwise
`e W ≤ (ρ - 1/2) y`. `physTerm` is the larger of the two.

`RowsHold l r m` states that the masses `m` satisfy every admissible row of the cell.
`Erdos361.Row0Ranges.smallCells_rowsHold` proves it.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0SmallCells

open SmallScale (anchor benchmark orders conductor fixedLabels rankBound gain height inclusion)

/-- The weighted rank `h r_i + k r_j` of a word in a quotient of order `e`: one label at order
`9` for six or more slots of one prefix, the ordinary rank at four and four slots, and
`rankBound` otherwise. -/
def wordRank (e h k I : ℕ) : ℕ :=
  if k = 0 ∧ 6 ≤ h ∧ e = 9 then h
  else if h = 4 ∧ k = 4 then 8 + 4 * ((e - 2 - fixedLabels e 4 4) / 4)
  else rankBound e h k I

/-- The normalized rank of a word in a quotient of order `e`, less the fee when the order has a
conductor bound. -/
def wordTerm (u v y : ℚ) (h k I e : ℕ) : ℚ :=
  match conductor e with
  | some c => ((wordRank e h k I : ℚ) - gain u v y h k c) / e
  | none => (wordRank e h k I : ℚ) / e

/-- The physical orders of eight slots, each with the largest rank `wordRank e 8 0 0 / 8`
there. -/
def physOrders : List (ℕ × ℕ) := [(19, 3), (36, 5), (43, 6)]

/-- The orders that a cap counts: those from `lower`, less the physical orders when `skip`. -/
def counted (lower : ℕ) (skip : Bool) (e : ℕ) : Bool :=
  decide (lower ≤ e) && !(skip && (physOrders.map Prod.fst).contains e)

/-- The largest normalized weighted rank of a word over the counted orders, and the full-period
rate `1 + (h + k - 2)/144` of the larger orders. -/
def wordCap (lower : ℕ) (skip : Bool) (u v y : ℚ) (h k I : ℕ) : ℚ :=
  (orders.filter (counted lower skip)).foldl (fun R e => max R (wordTerm u v y h k I e))
    (1 + ((h : ℚ) + k - 2) / 144)

/-- The physical bound of a window through `t` of period `y` at an order `e` of rank `ρ`. -/
def physTerm (t y : ℚ) (e ρ : ℕ) : ℚ :=
  max ((2 * ρ - 1) * y / (2 * e)) ((t + (ρ - 1) * y - 1 / 9) / e)

/-- The number of bins `⌈S/l⌉ - 1` of a cell with left endpoint `l`. -/
def binCount (l : ℚ) : ℕ := ⌈anchor / l⌉₊ - 1

/-- The order floor of a word: `8`, or `64` for four or more slots of the full prefix at a
period of at most four minima. -/
def FloorOK (p i h lower : ℕ) : Prop :=
  lower = 8 ∨ (lower = 64 ∧ i = 0 ∧ 4 ≤ h ∧ p ≤ 4)

/-- A row inequality of a cell. -/
inductive Row where
  /-- `m i ≤ min r (S - (i + 1) l)`. -/
  | site (i : ℕ)
  /-- `m (i + 1) ≤ m i`. -/
  | mono (i : ℕ)
  /-- `h` slots of prefix `i` at the period `p a`, with order floor `lower`. -/
  | pure (p i h lower : ℕ)
  /-- Eight slots of prefix `i` at the period `p a`, with the physical bound at the orders of
  `physOrders`. -/
  | phys (p i : ℕ)
  /-- `h` slots of prefix `i` and `k` slots of the shorter prefix `j` at the period `p a`, with
  order floor `lower`. -/
  | pair (p i j h k lower : ℕ)

namespace Row

/-- The admissible rows of a cell with `N` bins and left endpoint `l`:
indices inside the cell, a positive period, enough slots, a shorter second prefix, a word
within its budget, and a valid order floor. -/
def Admissible (l : ℚ) (N : ℕ) : Row → Prop
  | site i => i < N
  | mono i => i + 1 < N
  | pure p i h lower =>
    1 ≤ p ∧ i < N ∧ 2 ≤ h ∧ h * height l i < 1 + p * l ∧ FloorOK p i h lower
  | phys p i => 1 ≤ p ∧ i < N ∧ 8 * height l i < 1 + p * l
  | pair p i j h k lower =>
    1 ≤ p ∧ i < j ∧ j < N ∧ 1 ≤ h ∧ 1 ≤ k ∧ h * height l i + k * height l j < 1 + p * l ∧
      FloorOK p i h lower

/-- The right side of a row in the cell `[l, r]`. -/
def bound (l r : ℚ) : Row → ℚ
  | site i => min r (anchor - (i + 1) * l)
  | mono _ => 0
  | pure p i h lower => p * r * wordCap lower false (height l i) 0 (p * l) h 0 0 / h
  | phys p i =>
    max (p * r * wordCap 8 true (height l i) 0 (p * l) 8 0 0 / 8)
      (physOrders.foldl (fun R x => max R (physTerm (height l i) (p * r) x.1 x.2)) 0)
  | pair p i j h k lower =>
    p * r * wordCap lower false (height l i) (height l j) (p * l) h k (inclusion l r i j)

/-- The left side of a row at the masses `m`. -/
def value (m : ℕ → ℝ) : Row → ℝ
  | site i => m i
  | mono i => m (i + 1) - m i
  | pure p i _ _ => ∑ z ∈ Finset.range p, m (i + z)
  | phys p i => ∑ z ∈ Finset.range p, m (i + z)
  | pair p i j h k _ => h * ∑ z ∈ Finset.range p, m (i + z) + k * ∑ z ∈ Finset.range p, m (j + z)

/-- The coefficient of bin `t` in a row. -/
def coeff : Row → ℕ → ℤ
  | site i, t => if t = i then 1 else 0
  | mono i, t => (if t = i + 1 then 1 else 0) - (if t = i then 1 else 0)
  | pure p i _ _, t => if i ≤ t ∧ t < i + p then 1 else 0
  | phys p i, t => if i ≤ t ∧ t < i + p then 1 else 0
  | pair p i j h k _, t =>
    (if i ≤ t ∧ t < i + p then (h : ℤ) else 0) + (if j ≤ t ∧ t < j + p then (k : ℤ) else 0)

end Row

/-- The masses `m` satisfy every admissible row of the cell `[l, r]`. -/
def RowsHold (l r : ℚ) (m : ℕ → ℝ) : Prop :=
  ∀ row : Row, row.Admissible l (binCount l) → row.value m ≤ row.bound l r

/-- Masses that satisfy every row of the cell `[l, r]` have total at most `B`. -/
def CellBound (l r : ℚ) : Prop :=
  ∀ m : ℕ → ℝ, (∀ i, 0 ≤ m i) → RowsHold l r m →
    ∑ i ∈ Finset.range (binCount l), m i ≤ benchmark

end Erdos361.Certificates.Row0SmallCells
