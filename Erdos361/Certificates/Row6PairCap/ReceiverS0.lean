module

public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS0Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS0 : List (List Branch) :=
  receiverS0Part0 ++
  receiverS0Part1 ++
  receiverS0Part2 ++
  receiverS0Part3 ++
  receiverS0Part4 ++
  receiverS0Part5 ++
  receiverS0Part6 ++
  receiverS0Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS0_ok : receiverS0.all
    (fun block => block.all (branchOK ⟨1, 199⟩ ⟨711, 1599⟩)) = true := by
  simp [receiverS0, List.all_append, receiverS0Part0_ok,
    receiverS0Part1_ok,
    receiverS0Part2_ok,
    receiverS0Part3_ok,
    receiverS0Part4_ok,
    receiverS0Part5_ok,
    receiverS0Part6_ok,
    receiverS0Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS0_cover : receiverS0.all (blockOK 13) = true := by
  simp [receiverS0, List.all_append, receiverS0Part0_cover,
    receiverS0Part1_cover,
    receiverS0Part2_cover,
    receiverS0Part3_cover,
    receiverS0Part4_cover,
    receiverS0Part5_cover,
    receiverS0Part6_cover,
    receiverS0Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS0_domain : domainOK 13 receiverS0 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS0_table : tableOK ⟨1, 199⟩ ⟨711, 1599⟩ receiverS0 = true := by
  simp only [tableOK, receiverS0_domain, receiverS0_cover, receiverS0_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
