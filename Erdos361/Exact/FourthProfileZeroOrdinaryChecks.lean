module

public import Erdos361.Exact.FourthProfileZeroOrdinaryOrderCheck

/-! # Integer window checks at the fourth join -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Test the orders strictly below the threshold for the large-order estimate. -/
def fourthOrders (lo hi i h b : ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => fourthOrderCheck lo hi i h b q && fourthOrders lo hi i h b q

theorem fourthOrders_spec {lo hi i h b q : ℕ} (hc : fourthOrders lo hi i h b q = true)
    {e : ℕ} (he : e < q) : fourthOrderCheck lo hi i h b e = true := by
  induction q with
  | zero => exact False.elim (Nat.not_lt_zero e he)
  | succ q ih =>
    simp only [fourthOrders, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ he) with rfl | hlt
    · exact hc.1
    exact ih hc.2 hlt

/-- The cap b₀ on the shortened window, with the trim restored in b. -/
def fourthPureCheck (lo hi i h b b₀ q : ℕ) : Bool :=
  decide (3 ≤ h) && decide (1 ≤ q) && decide (b₀ ≤ b) &&
  decide (h * b₀ + h * 2100000 ≤ h * b + h * i * lo + 9000000 + lo) &&
  decide ((q + (h - 2 - if h % 2 = 0 then 1 else 0)) * hi ≤ q * h * b₀) &&
  fourthOrders lo hi i h b₀ q

namespace FourthOrdinary

/-- A single site, a pure word or a group using the fivefold bound.
Costs and interval endpoints are in units of one nine-millionth. -/
structure Block where
  cost : ℕ
  size : ℕ
  arity : ℕ
  short : ℕ
  threshold : ℕ

def Block.single (lo hi i : ℕ) (b : Block) : Bool :=
  decide (2100000 ≤ b.cost + (i + 1) * lo) ||
    fourthPureCheck lo hi i b.arity b.cost b.short b.threshold

def Block.group (lo hi i : ℕ) (b : Block) : Bool :=
  let g := b.size
  decide (2 ≤ g) && decide (g ≤ 5) && decide (g * hi < 2100000) &&
    decide (4 * g * hi ≤ 19 * b.cost) &&
    decide (20 * g * hi + 95 * 2100000 ≤ 95 * b.cost + 95 * i * lo + 19 * (9000000 + g * lo))

def Block.ok (lo hi i : ℕ) (b : Block) : Bool :=
  (decide (b.size = 1) && b.single lo hi i) || b.group lo hi i

def blocksOK (lo hi : ℕ) : ℕ → List Block → Bool
  | _, [] => true
  | i, b :: bs => b.ok lo hi i && blocksOK lo hi (i + b.size) bs

def span : List Block → ℕ
  | [] => 0
  | b :: bs => b.size + span bs

def price : List Block → ℕ
  | [] => 0
  | b :: bs => b.cost + price bs

/-- The mixed word covers slots zero and j. Lists of blocks cover the gaps. -/
structure Cell where
  lo : ℕ
  hi : ℕ
  j : ℕ
  h : ℕ
  left : List Block
  right : List Block
  slot : Block
  mixed : ℕ

def Cell.budget (c : Cell) : Bool :=
  decide (1 ≤ c.h) && decide (c.h ≤ 4) && decide (c.j * c.hi ≤ 2100000) &&
    decide (4 * 2100000 + c.h * 2100000 ≤ 9000000 + c.lo + c.h * (c.j * c.lo)) &&
    decide ((66 + c.h) * c.hi + 256 * c.slot.cost ≤ 256 * c.mixed + c.h * 64 * c.slot.cost)

def Cell.ok (c : Cell) : Bool :=
  c.budget && c.slot.single c.lo c.hi c.j &&
    blocksOK c.lo c.hi 1 c.left && blocksOK c.lo c.hi (c.j + 1) c.right &&
    decide (1 + span c.left = c.j) &&
    decide (2100000 ≤ (c.j + 1 + span c.right + 1) * c.lo) &&
    decide (price c.left + c.mixed + price c.right ≤ 299990)

def chain : ℕ → List Cell → Bool
  | x, [] => decide (400000 ≤ x)
  | x, c :: cs => decide (c.lo ≤ x) && chain c.hi cs

end FourthOrdinary

end Erdos361.Reciprocal
