module

public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS3Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS3 : List (List Branch) :=
  receiverS3Part0 ++
  receiverS3Part1 ++
  receiverS3Part2 ++
  receiverS3Part3 ++
  receiverS3Part4 ++
  receiverS3Part5 ++
  receiverS3Part6 ++
  receiverS3Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS3_ok : receiverS3.all
    (fun block => block.all (branchOK ⟨1, 99⟩ ⟨717, 1599⟩)) = true := by
  simp [receiverS3, List.all_append, receiverS3Part0_ok,
    receiverS3Part1_ok,
    receiverS3Part2_ok,
    receiverS3Part3_ok,
    receiverS3Part4_ok,
    receiverS3Part5_ok,
    receiverS3Part6_ok,
    receiverS3Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS3_cover : receiverS3.all (blockOK 13) = true := by
  simp [receiverS3, List.all_append, receiverS3Part0_cover,
    receiverS3Part1_cover,
    receiverS3Part2_cover,
    receiverS3Part3_cover,
    receiverS3Part4_cover,
    receiverS3Part5_cover,
    receiverS3Part6_cover,
    receiverS3Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS3_domain : domainOK 13 receiverS3 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS3_table : tableOK ⟨1, 99⟩ ⟨717, 1599⟩ receiverS3 = true := by
  simp only [tableOK, receiverS3_domain, receiverS3_cover, receiverS3_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
