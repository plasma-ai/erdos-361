module

public import Erdos361.Certificates.Ranks.Checker

/-!
# Rank checker for the T3 upper pair cap at class 210

For orders `e ≥ 15`, the half-pair bound of row 18 on `[2/5, 4/9]` uses the rank costs of
the sorted label minima, with the complementary tail length `L = 1 - s` as the budget.
A witness of `Ranks.credit` charges its ranks to singletons and pairs, and the comparison
`(m + 1) s ≤ e s/4 + (1 - s) · credit` is checked at both cutoff endpoints `s = 2/5` and
`s = 4/9`. Both sides are affine in `s`, so the endpoints cover the strip.
-/

@[expose] public section

namespace Erdos361.Certificates.T3UpperRanks

open Ranks

/-- The two endpoint comparisons of the upper rank bound, with budget `1 - s` and no
zero-class charge. -/
def upperOK (e m : ℕ) (w : Witness) : Bool :=
  match credit 210 e m w with
  | none => false
  | some weight =>
    capOK e m (NQ.ofFrac 2 5) (NQ.ofFrac 3 5) (NQ.ofNat 0) (NQ.ofFrac 1 10) weight &&
    capOK e m (NQ.ofFrac 4 9) (NQ.ofFrac 5 9) (NQ.ofNat 0) (NQ.ofFrac 1 9) weight

end Erdos361.Certificates.T3UpperRanks
