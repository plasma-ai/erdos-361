module

public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS13Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS13 : List (List Branch) :=
  receiverS13Part0 ++
  receiverS13Part1 ++
  receiverS13Part2 ++
  receiverS13Part3 ++
  receiverS13Part4 ++
  receiverS13Part5 ++
  receiverS13Part6 ++
  receiverS13Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS13_ok : receiverS13.all
    (fun block => block.all (branchOK ⟨13, 399⟩ ⟨741, 1599⟩)) = true := by
  simp [receiverS13, List.all_append, receiverS13Part0_ok,
    receiverS13Part1_ok,
    receiverS13Part2_ok,
    receiverS13Part3_ok,
    receiverS13Part4_ok,
    receiverS13Part5_ok,
    receiverS13Part6_ok,
    receiverS13Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS13_cover : receiverS13.all (blockOK 13) = true := by
  simp [receiverS13, List.all_append, receiverS13Part0_cover,
    receiverS13Part1_cover,
    receiverS13Part2_cover,
    receiverS13Part3_cover,
    receiverS13Part4_cover,
    receiverS13Part5_cover,
    receiverS13Part6_cover,
    receiverS13Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS13_domain : domainOK 13 receiverS13 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS13_table : tableOK ⟨13, 399⟩ ⟨741, 1599⟩ receiverS13 = true := by
  simp only [tableOK, receiverS13_domain, receiverS13_cover, receiverS13_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
