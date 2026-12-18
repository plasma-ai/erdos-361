module

public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS1Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS1 : List (List Branch) :=
  receiverS1Part0 ++
  receiverS1Part1 ++
  receiverS1Part2 ++
  receiverS1Part3 ++
  receiverS1Part4 ++
  receiverS1Part5 ++
  receiverS1Part6 ++
  receiverS1Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS1_ok : receiverS1.all
    (fun block => block.all (branchOK ⟨80, 11906⟩ ⟨713, 1599⟩)) = true := by
  simp [receiverS1, List.all_append, receiverS1Part0_ok,
    receiverS1Part1_ok,
    receiverS1Part2_ok,
    receiverS1Part3_ok,
    receiverS1Part4_ok,
    receiverS1Part5_ok,
    receiverS1Part6_ok,
    receiverS1Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS1_cover : receiverS1.all (blockOK 13) = true := by
  simp [receiverS1, List.all_append, receiverS1Part0_cover,
    receiverS1Part1_cover,
    receiverS1Part2_cover,
    receiverS1Part3_cover,
    receiverS1Part4_cover,
    receiverS1Part5_cover,
    receiverS1Part6_cover,
    receiverS1Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS1_domain : domainOK 13 receiverS1 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS1_table : tableOK ⟨80, 11906⟩ ⟨713, 1599⟩ receiverS1 = true := by
  simp only [tableOK, receiverS1_domain, receiverS1_cover, receiverS1_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
