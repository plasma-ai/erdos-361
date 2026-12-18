module

public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS10Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS10 : List (List Branch) :=
  receiverS10Part0 ++
  receiverS10Part1 ++
  receiverS10Part2 ++
  receiverS10Part3 ++
  receiverS10Part4 ++
  receiverS10Part5 ++
  receiverS10Part6 ++
  receiverS10Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS10_ok : receiverS10.all
    (fun block => block.all (branchOK ⟨1, 39⟩ ⟨23, 49⟩)) = true := by
  simp [receiverS10, List.all_append, receiverS10Part0_ok,
    receiverS10Part1_ok,
    receiverS10Part2_ok,
    receiverS10Part3_ok,
    receiverS10Part4_ok,
    receiverS10Part5_ok,
    receiverS10Part6_ok,
    receiverS10Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS10_cover : receiverS10.all (blockOK 13) = true := by
  simp [receiverS10, List.all_append, receiverS10Part0_cover,
    receiverS10Part1_cover,
    receiverS10Part2_cover,
    receiverS10Part3_cover,
    receiverS10Part4_cover,
    receiverS10Part5_cover,
    receiverS10Part6_cover,
    receiverS10Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS10_domain : domainOK 13 receiverS10 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS10_table : tableOK ⟨1, 39⟩ ⟨23, 49⟩ receiverS10 = true := by
  simp only [tableOK, receiverS10_domain, receiverS10_cover, receiverS10_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
