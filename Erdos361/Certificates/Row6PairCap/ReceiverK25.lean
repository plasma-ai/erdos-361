module

public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverK25Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK)

/-- All half-support blocks of the class. -/
def receiverK25 : List (List Branch) :=
  receiverK25Part0 ++
  receiverK25Part1 ++
  receiverK25Part2 ++
  receiverK25Part3 ++
  receiverK25Part4 ++
  receiverK25Part5 ++
  receiverK25Part6 ++
  receiverK25Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverK25_ok : receiverK25.all
    (fun block => block.all (fun (T, Q, rows) => receiverOK 13 T Q ⟨1, 24⟩ ⟨149, 319⟩ rows)) = true := by
  simp [receiverK25, List.all_append, receiverK25Part0_ok,
    receiverK25Part1_ok,
    receiverK25Part2_ok,
    receiverK25Part3_ok,
    receiverK25Part4_ok,
    receiverK25Part5_ok,
    receiverK25Part6_ok,
    receiverK25Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverK25_cover : receiverK25.all (blockOK 13) = true := by
  simp [receiverK25, List.all_append, receiverK25Part0_cover,
    receiverK25Part1_cover,
    receiverK25Part2_cover,
    receiverK25Part3_cover,
    receiverK25Part4_cover,
    receiverK25Part5_cover,
    receiverK25Part6_cover,
    receiverK25Part7_cover]

end Erdos361.Certificates.Row6PairCap
