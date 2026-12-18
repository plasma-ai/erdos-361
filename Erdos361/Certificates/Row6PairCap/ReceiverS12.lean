module

public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS12Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS12 : List (List Branch) :=
  receiverS12Part0 ++
  receiverS12Part1 ++
  receiverS12Part2 ++
  receiverS12Part3 ++
  receiverS12Part4 ++
  receiverS12Part5 ++
  receiverS12Part6 ++
  receiverS12Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS12_ok : receiverS12.all
    (fun block => block.all (branchOK ⟨3, 99⟩ ⟨739, 1599⟩)) = true := by
  simp [receiverS12, List.all_append, receiverS12Part0_ok,
    receiverS12Part1_ok,
    receiverS12Part2_ok,
    receiverS12Part3_ok,
    receiverS12Part4_ok,
    receiverS12Part5_ok,
    receiverS12Part6_ok,
    receiverS12Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS12_cover : receiverS12.all (blockOK 13) = true := by
  simp [receiverS12, List.all_append, receiverS12Part0_cover,
    receiverS12Part1_cover,
    receiverS12Part2_cover,
    receiverS12Part3_cover,
    receiverS12Part4_cover,
    receiverS12Part5_cover,
    receiverS12Part6_cover,
    receiverS12Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS12_domain : domainOK 13 receiverS12 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS12_table : tableOK ⟨3, 99⟩ ⟨739, 1599⟩ receiverS12 = true := by
  simp only [tableOK, receiverS12_domain, receiverS12_cover, receiverS12_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
