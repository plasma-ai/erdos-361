module

public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS6Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS6 : List (List Branch) :=
  receiverS6Part0 ++
  receiverS6Part1 ++
  receiverS6Part2 ++
  receiverS6Part3 ++
  receiverS6Part4 ++
  receiverS6Part5 ++
  receiverS6Part6 ++
  receiverS6Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS6_ok : receiverS6.all
    (fun block => block.all (branchOK ⟨3, 199⟩ ⟨723, 1599⟩)) = true := by
  simp [receiverS6, List.all_append, receiverS6Part0_ok,
    receiverS6Part1_ok,
    receiverS6Part2_ok,
    receiverS6Part3_ok,
    receiverS6Part4_ok,
    receiverS6Part5_ok,
    receiverS6Part6_ok,
    receiverS6Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS6_cover : receiverS6.all (blockOK 13) = true := by
  simp [receiverS6, List.all_append, receiverS6Part0_cover,
    receiverS6Part1_cover,
    receiverS6Part2_cover,
    receiverS6Part3_cover,
    receiverS6Part4_cover,
    receiverS6Part5_cover,
    receiverS6Part6_cover,
    receiverS6Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS6_domain : domainOK 13 receiverS6 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS6_table : tableOK ⟨3, 199⟩ ⟨723, 1599⟩ receiverS6 = true := by
  simp only [tableOK, receiverS6_domain, receiverS6_cover, receiverS6_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
