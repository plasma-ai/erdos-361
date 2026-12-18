module

public import Erdos361.Certificates.Row6PairCap.Checker
public import Erdos361.Certificates.Row6PairCap.ReceiverK0

/-!
# Strict receiver costs at order thirteen

A branch with no rows uses the packing cost. For the rest we keep
the cost of the given receiver dual, before comparing it to 13 · 3/28.
-/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (WeightedRow sum Branch)

/-- Check that the receiver cost lies strictly below the benchmark. -/
def receiverStrict (lo C : NQ) (Q : List ℕ) (rows : List WeightedRow) : Bool :=
  let cost := if rows.isEmpty then NQ.nsmul (Q.length + 1) (NQ.tsub cutoff lo)
    else sum (fun (r, w) => NQ.mul w (receiverRhs lo C r)) rows
  NQ.lt cost (NQ.nsmul 13 bound)

/-- The only possible tie at the short cutoff has consecutive positive labels. -/
def shortOrTie (b : Branch) : Bool :=
  receiverStrict ⟨0, 0⟩ cutoff b.2.1 b.2.2 ||
    (b.1 == [0, 1, 2, 3, 4, 5] && b.2.1 == [1, 2, 3, 4, 5])

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem short_or_tie : receiverK0.all (fun block => block.all shortOrTie) = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
