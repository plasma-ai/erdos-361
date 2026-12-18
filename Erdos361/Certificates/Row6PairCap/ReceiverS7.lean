module

public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS7Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS7 : List (List Branch) :=
  receiverS7Part0 ++
  receiverS7Part1 ++
  receiverS7Part2 ++
  receiverS7Part3 ++
  receiverS7Part4 ++
  receiverS7Part5 ++
  receiverS7Part6 ++
  receiverS7Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS7_ok : receiverS7.all
    (fun block => block.all (branchOK ⟨7, 399⟩ ⟨727, 1599⟩)) = true := by
  simp [receiverS7, List.all_append, receiverS7Part0_ok,
    receiverS7Part1_ok,
    receiverS7Part2_ok,
    receiverS7Part3_ok,
    receiverS7Part4_ok,
    receiverS7Part5_ok,
    receiverS7Part6_ok,
    receiverS7Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS7_cover : receiverS7.all (blockOK 13) = true := by
  simp [receiverS7, List.all_append, receiverS7Part0_cover,
    receiverS7Part1_cover,
    receiverS7Part2_cover,
    receiverS7Part3_cover,
    receiverS7Part4_cover,
    receiverS7Part5_cover,
    receiverS7Part6_cover,
    receiverS7Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS7_domain : domainOK 13 receiverS7 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS7_table : tableOK ⟨7, 399⟩ ⟨727, 1599⟩ receiverS7 = true := by
  simp only [tableOK, receiverS7_domain, receiverS7_cover, receiverS7_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
