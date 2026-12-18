module

public import Erdos361.Certificates.Row17Dense.Checker

/-! # Small saturated reverse-pair supports for the half-pair comparison -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Small

open Row17Dense.Kernel (level)

/-- A supported label and two entries from the three-point companion set reach the target. -/
def pairHit (d b : ℕ) (E : List ℕ) (r t : ℕ) : Bool :=
  (0 :: E).any fun c => ([0, r, t] : List ℕ).any fun x => ([0, r, t] : List ℕ).any fun y =>
    (c + x + y) % d == b

/-- A direct target word and a shorter word that uses a label of the fixed tail support. -/
structure SevenRow where
  target : ℕ
  support : List ℕ
  label : ℕ
  direct : ℕ
  tail : ℕ
  deriving DecidableEq

/-- The direct arity is at most six, and at least four thirds of the tail arity. -/
def sevenRowOK (R : SevenRow) : Bool :=
  (4 ≤ R.direct) && (R.direct ≤ 6) && (0 < R.tail) &&
  (4 * R.tail ≤ 3 * R.direct) && (R.direct * R.label % 7 == R.target) &&
  (0 :: R.support).any (fun c => (c + R.tail * R.label) % 7 == R.target)

/-- Every pair-omitting three-point support and nonzero companion is covered. -/
def sevenOK (rows : List SevenRow) : Bool :=
  (List.range' 1 6).all fun b => (level 7 b 2).all fun E =>
    (List.range' 1 6).all fun r => pairHit 7 b E r r ||
      rows.any (fun R => R.target == b && R.support == E && R.label == r && sevenRowOK R)

/-- On order nine, two distinct nonzero companions always give a target hit. -/
def nineTargetOK (b : ℕ) : Bool :=
  (level 9 b 3).all fun E => (List.range' 1 8).all fun r => (List.range' (r + 1) (8 - r)).all
    fun t => pairHit 9 b E r t

/-- Both possible order-nine targets on exact multiples of sixty. -/
def nineOK : Bool := ([3, 6] : List ℕ).all nineTargetOK

end Erdos361.Certificates.Row16G15Small
