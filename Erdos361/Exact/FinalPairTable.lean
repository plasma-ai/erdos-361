module

public import Erdos361.Exact.FinalPairCost
public import Erdos361.Certificates.Row6PairCap.ReceiverK25
public import Erdos361.Certificates.Row6PairCap.SmallTables

/-!
# The strict receiver tables for positive least scales

The fifteen small classes and the full class all have a strict cost
bound at order thirteen, with no exceptional branch.
-/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

/-- Check the receiver cost on every support and positive subset of one class. -/
def strictTable (lo C : NQ) (table : List (List Cert6C.Branch)) : Bool :=
  table.all fun block => block.all fun b => receiverStrict lo C b.2.1 b.2.2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem full_strict : strictTable ⟨1, 24⟩ ⟨149, 319⟩ receiverK25 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem small_strict : smallTables.all (fun p => strictTable p.1.1 p.1.2 p.2) = true := by
  decide +kernel

end Erdos361.Certificates.Row6PairCap
