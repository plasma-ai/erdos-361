module

public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS2Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS2 : List (List Branch) :=
  receiverS2Part0 ++
  receiverS2Part1 ++
  receiverS2Part2 ++
  receiverS2Part3 ++
  receiverS2Part4 ++
  receiverS2Part5 ++
  receiverS2Part6 ++
  receiverS2Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS2_ok : receiverS2.all
    (fun block => block.all (branchOK ⟨5, 566⟩ ⟨179, 399⟩)) = true := by
  simp [receiverS2, List.all_append, receiverS2Part0_ok,
    receiverS2Part1_ok,
    receiverS2Part2_ok,
    receiverS2Part3_ok,
    receiverS2Part4_ok,
    receiverS2Part5_ok,
    receiverS2Part6_ok,
    receiverS2Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS2_cover : receiverS2.all (blockOK 13) = true := by
  simp [receiverS2, List.all_append, receiverS2Part0_cover,
    receiverS2Part1_cover,
    receiverS2Part2_cover,
    receiverS2Part3_cover,
    receiverS2Part4_cover,
    receiverS2Part5_cover,
    receiverS2Part6_cover,
    receiverS2Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS2_domain : domainOK 13 receiverS2 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS2_table : tableOK ⟨5, 566⟩ ⟨179, 399⟩ receiverS2 = true := by
  simp only [tableOK, receiverS2_domain, receiverS2_cover, receiverS2_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
