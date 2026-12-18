module

public import Erdos361.Certificates.Ranks.Checker

/-!
# Rank checker for the T3 pair cap at class 30

For orders `e ≥ 11`, the moving half-pair bound uses the rank costs of the sorted label minima.
A witness of `Ranks.credit` charges its ranks to singletons and pairs. The checker compares
`(m + 1) s ≤ e (3s - 1/2)/7 + L · credit` with budget `L = 11/20` at both cutoff endpoints
`s = 2/5` and `s = 11/24`. Both sides are affine in `s`, so the endpoints cover the strip.
-/

@[expose] public section

namespace Erdos361.Certificates.T3PairRanks

open Ranks

/-- The two endpoint comparisons of the pair-cap rank bound, with budget `11/20` and no
zero-class charge. -/
def pairCapOK (e m : ℕ) (w : Witness) : Bool :=
  match credit 30 e m w with
  | none => false
  | some weight =>
    capOK e m (NQ.ofFrac 2 5) (NQ.ofFrac 11 20) (NQ.ofNat 0) (NQ.ofFrac 1 10) weight &&
    capOK e m (NQ.ofFrac 11 24) (NQ.ofFrac 11 20) (NQ.ofNat 0) (NQ.ofFrac 1 8) weight

end Erdos361.Certificates.T3PairRanks
