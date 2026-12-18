module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Row inequalities of the small-scale cells at the all-pass anchor

Let `S = 7/30` and `B = 1/30`. For a padding scale `y` in a closed cell `[l, r]`, the prefix
of length `S` is split into `N = ⌈S/l⌉` bins with upper endpoints `S - i y`, and `m i`
is the limiting normalized mass of bin `i`. Four families of linear inequalities
bound these masses.

* the site bound `m i ≤ min r (S - i l)`;
* monotonicity `m (i + 1) ≤ m i`;
* the pure word bound `m i ≤ r · allowed / h`, for `h` slots of prefix `i`;
* the pair word bound `h m i + k m j ≤ r · allowed`, for `h` slots of prefix `i` and `k` of
  the shorter prefix `j`.

Each word must fit its budget, `h (S - i l) + k (S - j l) < 1 + l`, and `allowed` is the
largest normalized rank of the word over the quotient orders, after the physical hole fees
charged against the conductor bounds. The padding multiple is `p = 1`.

`RowsHold l r m` states that the masses `m` satisfy every admissible row of the cell.
-/

@[expose] public section

namespace Erdos361.Certificates.SmallScale

/-- The cutoff `S = 7/30` of the all-pass anchor. -/
def anchor : ℚ := 7 / 30

/-- The bound `B = 1/30` on the limiting prefix mass. -/
def benchmark : ℚ := 1 / 30

/-- Every target is a multiple of `60060`, so no quotient order dividing it occurs. -/
def period : ℕ := 60060

/-- The orders `8 ≤ e < 144` that do not divide the period. Larger orders are covered by
the full-period bound `1 + (h + k - 2)/144`. -/
def orders : List ℕ := (List.range' 8 136).filter (fun e => ¬ e ∣ period)

/-- The orders with a literal exclusion at four and four slots. -/
def literalOrders : List ℕ := [8, 16, 24, 32, 36, 40]

/-- The conductor bounds `C_e` indexed by quotient order. -/
def conductorTable : List (ℕ × ℚ) :=
  [(8, 1/4), (9, 7/25), (16, 7/30), (17, 1/5), (18, 7/30), (19, 1/5), (23, 29/150),
    (24, 1/8), (25, 7/30), (27, 7/30), (29, 32/165), (31, 4/21), (37, 7/37), (41, 13/69),
    (43, 18/95), (47, 16/85)]

/-- The conductor bound of an order, if it has one. -/
def conductor (e : ℕ) : Option ℚ := conductorTable.lookup e

/-- The labels that the half-word reflection removes: none unless both multiplicities are
even, then one fixed label for an odd order and two for an even order. -/
def fixedLabels (e h k : ℕ) : ℕ :=
  if h % 2 = 0 ∧ k % 2 = 0 then (if e % 2 = 1 then 1 else 2) else 0

/-- The largest weighted rank `h r_i + k r_j` of a word with `h` slots of the long prefix
and `k` of the short one in a quotient of order `e`, from Kneser's theorem
`h (r_i - 1) + k (r_j - 1) ≤ e - 2 - f` and the nesting `r_i - 1 ≥ min(k, I) (r_j - 1)`,
with the literal exclusion at four and four slots. -/
def rankBound (e h k I : ℕ) : ℕ :=
  let f := fixedLabels e h k
  let g := Nat.gcd h k
  let M := g * ((e - 2 - f) / g)
  if k = 0 then h + M else
    let M := if h = 4 ∧ k = 4 ∧ e ∈ literalOrders then min M (4 * ((e - 2 - f) / 4 - 1)) else M
    let I := min I k
    h + k + ((List.range (M / (h * I + k) + 1)).map
      (fun v => h * ((M - k * v) / h) + k * v)).foldl max 0

/-- The hole fee of one zero class at height `w`, period `y` and conductor `c`. -/
def gainOne (w y c : ℚ) : ℚ :=
  if 2 * w - y ≤ c then 1 / 2 else max 0 (min (1 / 4) (1 - (2 * w - c) / (2 * y)))

/-- The joint hole fee of two zero classes at heights `u` and `v`. -/
def gainPair (u v y c : ℚ) : ℚ :=
  if u + v - y ≤ c then 1 else max 0 (min (1 / 2) (2 - (u + v - c) / y))

/-- The fee charged against the rank of a word. -/
def gain (u v y : ℚ) (h k : ℕ) (c : ℚ) : ℚ :=
  if k = 0 then h * gainOne u y c
  else max (h * gainOne u y c + k * gainOne v y c) ((min h k : ℕ) * gainPair u v y c)

/-- The normalized rank of a word in a quotient of order `e`, less the fee when the order
has a conductor bound. -/
def orderTerm (u v y : ℚ) (h k I e : ℕ) : ℚ :=
  match conductor e with
  | some c => (rankBound e h k I : ℚ) / e - gain u v y h k c / e
  | none => (rankBound e h k I : ℚ) / e

/-- The largest normalized weighted rank over all quotient orders. -/
def orderCap (u v y : ℚ) (h k I : ℕ) : ℚ :=
  orders.foldl (fun R e => max R (orderTerm u v y h k I e)) (1 + ((h : ℚ) + k - 2) / 144)

/-- The ordinary rank at four and four slots in an order with a literal exclusion, less
the fee when the order has a conductor bound. -/
def literalTerm (u v y : ℚ) (e : ℕ) : ℚ :=
  ((8 + 4 * ((e - 2 - fixedLabels e 4 4) / 4) : ℕ) -
    (match conductor e with
      | some c => gain u v y 4 4 c
      | none => 0)) / e

/-- The normalized weighted rank used by a word row: the cap over all orders, with the
ordinary rank restored at four and four slots in the orders with a literal exclusion. -/
def allowed (u v y : ℚ) (h k I : ℕ) : ℚ :=
  if h = 4 ∧ k = 4 then
    (literalOrders.filter (fun e => ¬ e ∣ period)).foldl (fun A e => max A (literalTerm u v y e))
      (orderCap u v y h k I)
  else orderCap u v y h k I

/-- The number of bins `⌈S/l⌉` of a cell with left endpoint `l`. -/
def binCount (l : ℚ) : ℕ := ⌈anchor / l⌉₊

/-- The upper endpoint `S - i l` of bin `i` at the left endpoint of the cell. -/
def height (l : ℚ) (i : ℕ) : ℚ := anchor - i * l

/-- The inclusion count `max(1, ⌊(S - i r)/(S - j l)⌋)` of the short prefix `j` in the long
prefix `i`. -/
def inclusion (l r : ℚ) (i j : ℕ) : ℕ := max 1 ⌊(anchor - i * r) / height l j⌋₊

/-- A row inequality of a cell. -/
inductive Row where
  /-- `m i ≤ min r (S - i l)`. -/
  | site (i : ℕ)
  /-- `m (i + 1) ≤ m i`. -/
  | mono (i : ℕ)
  /-- `h` slots of prefix `i`. -/
  | pure (i h : ℕ)
  /-- `h` slots of prefix `i` and `k` slots of the shorter prefix `j`. -/
  | pair (i j h k : ℕ)

namespace Row

/-- The admissible rows in a cell with `N` bins and left endpoint
`l`: indices inside the cell, positive multiplicities, a shorter second prefix, and a word
within its budget. -/
def Admissible (l : ℚ) (N : ℕ) : Row → Prop
  | site i => i < N
  | mono i => i + 1 < N
  | pure i h => i < N ∧ 1 ≤ h ∧ h * height l i < 1 + l
  | pair i j h k => i < j ∧ j < N ∧ 1 ≤ h ∧ 1 ≤ k ∧ h * height l i + k * height l j < 1 + l

/-- The right side of a row in the cell `[l, r]`. -/
def bound (l r : ℚ) : Row → ℚ
  | site i => min r (height l i)
  | mono _ => 0
  | pure i h => r * allowed (height l i) 0 l h 0 0 / h
  | pair i j h k => r * allowed (height l i) (height l j) l h k (inclusion l r i j)

/-- The left side of a row at the masses `m`. -/
def value (m : ℕ → ℝ) : Row → ℝ
  | site i => m i
  | mono i => m (i + 1) - m i
  | pure i _ => m i
  | pair i j h k => h * m i + k * m j

/-- The coefficient of bin `t` in a row. -/
def coeff : Row → ℕ → ℤ
  | site i, t => if t = i then 1 else 0
  | mono i, t => (if t = i + 1 then 1 else 0) - (if t = i then 1 else 0)
  | pure i _, t => if t = i then 1 else 0
  | pair i j h k, t => (if t = i then (h : ℤ) else 0) + (if t = j then (k : ℤ) else 0)

end Row

/-- The masses `m` satisfy every admissible row of the cell `[l, r]`. -/
def RowsHold (l r : ℚ) (m : ℕ → ℝ) : Prop :=
  ∀ row : Row, row.Admissible l (binCount l) → row.value m ≤ row.bound l r

/-- Masses that satisfy every row of the cell `[l, r]` have total at most `B`. -/
def CellBound (l r : ℚ) : Prop :=
  ∀ m : ℕ → ℝ, (∀ i, 0 ≤ m i) → RowsHold l r m →
    ∑ i ∈ Finset.range (binCount l), m i ≤ benchmark

end Erdos361.Certificates.SmallScale
