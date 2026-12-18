module

public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS9Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS9 : List (List Branch) :=
  receiverS9Part0 ++
  receiverS9Part1 ++
  receiverS9Part2 ++
  receiverS9Part3 ++
  receiverS9Part4 ++
  receiverS9Part5 ++
  receiverS9Part6 ++
  receiverS9Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS9_ok : receiverS9.all
    (fun block => block.all (branchOK ⟨9, 399⟩ ⟨733, 1599⟩)) = true := by
  simp [receiverS9, List.all_append, receiverS9Part0_ok,
    receiverS9Part1_ok,
    receiverS9Part2_ok,
    receiverS9Part3_ok,
    receiverS9Part4_ok,
    receiverS9Part5_ok,
    receiverS9Part6_ok,
    receiverS9Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS9_cover : receiverS9.all (blockOK 13) = true := by
  simp [receiverS9, List.all_append, receiverS9Part0_cover,
    receiverS9Part1_cover,
    receiverS9Part2_cover,
    receiverS9Part3_cover,
    receiverS9Part4_cover,
    receiverS9Part5_cover,
    receiverS9Part6_cover,
    receiverS9Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS9_domain : domainOK 13 receiverS9 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS9_table : tableOK ⟨9, 399⟩ ⟨733, 1599⟩ receiverS9 = true := by
  simp only [tableOK, receiverS9_domain, receiverS9_cover, receiverS9_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
