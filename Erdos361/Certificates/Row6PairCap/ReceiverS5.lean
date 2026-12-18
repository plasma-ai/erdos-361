module

public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS5Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS5 : List (List Branch) :=
  receiverS5Part0 ++
  receiverS5Part1 ++
  receiverS5Part2 ++
  receiverS5Part3 ++
  receiverS5Part4 ++
  receiverS5Part5 ++
  receiverS5Part6 ++
  receiverS5Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS5_ok : receiverS5.all
    (fun block => block.all (branchOK ⟨5, 377⟩ ⟨1443, 3199⟩)) = true := by
  simp [receiverS5, List.all_append, receiverS5Part0_ok,
    receiverS5Part1_ok,
    receiverS5Part2_ok,
    receiverS5Part3_ok,
    receiverS5Part4_ok,
    receiverS5Part5_ok,
    receiverS5Part6_ok,
    receiverS5Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS5_cover : receiverS5.all (blockOK 13) = true := by
  simp [receiverS5, List.all_append, receiverS5Part0_cover,
    receiverS5Part1_cover,
    receiverS5Part2_cover,
    receiverS5Part3_cover,
    receiverS5Part4_cover,
    receiverS5Part5_cover,
    receiverS5Part6_cover,
    receiverS5Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS5_domain : domainOK 13 receiverS5 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS5_table : tableOK ⟨5, 377⟩ ⟨1443, 3199⟩ receiverS5 = true := by
  simp only [tableOK, receiverS5_domain, receiverS5_cover, receiverS5_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
