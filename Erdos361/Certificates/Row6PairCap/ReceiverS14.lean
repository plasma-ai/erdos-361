module

public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS14Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS14 : List (List Branch) :=
  receiverS14Part0 ++
  receiverS14Part1 ++
  receiverS14Part2 ++
  receiverS14Part3 ++
  receiverS14Part4 ++
  receiverS14Part5 ++
  receiverS14Part6 ++
  receiverS14Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS14_ok : receiverS14.all
    (fun block => block.all (branchOK ⟨7, 199⟩ ⟨371, 799⟩)) = true := by
  simp [receiverS14, List.all_append, receiverS14Part0_ok,
    receiverS14Part1_ok,
    receiverS14Part2_ok,
    receiverS14Part3_ok,
    receiverS14Part4_ok,
    receiverS14Part5_ok,
    receiverS14Part6_ok,
    receiverS14Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS14_cover : receiverS14.all (blockOK 13) = true := by
  simp [receiverS14, List.all_append, receiverS14Part0_cover,
    receiverS14Part1_cover,
    receiverS14Part2_cover,
    receiverS14Part3_cover,
    receiverS14Part4_cover,
    receiverS14Part5_cover,
    receiverS14Part6_cover,
    receiverS14Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS14_domain : domainOK 13 receiverS14 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS14_table : tableOK ⟨7, 199⟩ ⟨371, 799⟩ receiverS14 = true := by
  simp only [tableOK, receiverS14_domain, receiverS14_cover, receiverS14_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
