module

public import Erdos361.Certificates.Ranks.Checker

/-! # Exact finite order checks for P7 repeats -/

@[expose] public section

namespace Erdos361.Certificates.A10.P7Ranks

/-- The fixed cutoff at three tenths. -/
def cutoff : NQ := .ofFrac 3 10

/-- The least-scale floor in the middle P7 anchor. -/
def minimum : NQ := .ofFrac 17 200

/-- The uniform budget of the saturated tail. -/
def budget : NQ := .ofFrac 49 80

/-- The maximum packed mass over the finite quotient orders. -/
def cap : NQ := .ofFrac 293 5400

/-- The width available to a label after a passing repeat charge and the least-scale floor. -/
def rankWidth (e j : ℕ) : NQ :=
  cutoff.tsub (minimum.max (budget.mul (Ranks.singleCredit (Ranks.quotients 60 e) e j)))

/-- The sum of available widths for the positive ranks. -/
def widths (e : ℕ) : ℕ → NQ
  | 0 => .ofNat 0
  | m + 1 => (widths e m).add (rankWidth e (m + 1))

/-- The next rank passes the two-copy test, and all widths through the recorded rank
fit the finite order cap after adding the zero-class width. -/
def orderOK (e m : ℕ) : Bool :=
  Ranks.singleOK (Ranks.quotients 60 e) e (m + 1) 2 &&
    ((cutoff.tsub minimum).add (widths e m)).le (cap.nsmul e)

/-- Check one entry per odd order, skipping the orders that divide sixty. -/
def ordersOK (data : List ℕ) : Bool :=
  (List.range 32).all fun i =>
    let e := 7 + 2 * i
    Nat.beq (Nat.mod 60 e) 0 || orderOK e (data[i]?.getD 0)

end Erdos361.Certificates.A10.P7Ranks
