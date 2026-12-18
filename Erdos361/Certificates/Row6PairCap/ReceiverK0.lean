module

public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverK0Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK)

/-- All half-support blocks of the class. -/
def receiverK0 : List (List Branch) :=
  receiverK0Part0 ++
  receiverK0Part1 ++
  receiverK0Part2 ++
  receiverK0Part3 ++
  receiverK0Part4 ++
  receiverK0Part5 ++
  receiverK0Part6 ++
  receiverK0Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverK0_ok : receiverK0.all
    (fun block => block.all (fun (T, Q, rows) => receiverOK 13 T Q ⟨0, 0⟩ ⟨37, 83⟩ rows)) = true := by
  simp [receiverK0, List.all_append, receiverK0Part0_ok,
    receiverK0Part1_ok,
    receiverK0Part2_ok,
    receiverK0Part3_ok,
    receiverK0Part4_ok,
    receiverK0Part5_ok,
    receiverK0Part6_ok,
    receiverK0Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverK0_cover : receiverK0.all (blockOK 13) = true := by
  simp [receiverK0, List.all_append, receiverK0Part0_cover,
    receiverK0Part1_cover,
    receiverK0Part2_cover,
    receiverK0Part3_cover,
    receiverK0Part4_cover,
    receiverK0Part5_cover,
    receiverK0Part6_cover,
    receiverK0Part7_cover]

end Erdos361.Certificates.Row6PairCap
