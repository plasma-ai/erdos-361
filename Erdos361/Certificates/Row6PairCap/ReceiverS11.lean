module

public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS11Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS11 : List (List Branch) :=
  receiverS11Part0 ++
  receiverS11Part1 ++
  receiverS11Part2 ++
  receiverS11Part3 ++
  receiverS11Part4 ++
  receiverS11Part5 ++
  receiverS11Part6 ++
  receiverS11Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS11_ok : receiverS11.all
    (fun block => block.all (branchOK ⟨11, 399⟩ ⟨369, 799⟩)) = true := by
  simp [receiverS11, List.all_append, receiverS11Part0_ok,
    receiverS11Part1_ok,
    receiverS11Part2_ok,
    receiverS11Part3_ok,
    receiverS11Part4_ok,
    receiverS11Part5_ok,
    receiverS11Part6_ok,
    receiverS11Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS11_cover : receiverS11.all (blockOK 13) = true := by
  simp [receiverS11, List.all_append, receiverS11Part0_cover,
    receiverS11Part1_cover,
    receiverS11Part2_cover,
    receiverS11Part3_cover,
    receiverS11Part4_cover,
    receiverS11Part5_cover,
    receiverS11Part6_cover,
    receiverS11Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS11_domain : domainOK 13 receiverS11 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS11_table : tableOK ⟨11, 399⟩ ⟨369, 799⟩ receiverS11 = true := by
  simp only [tableOK, receiverS11_domain, receiverS11_cover, receiverS11_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
