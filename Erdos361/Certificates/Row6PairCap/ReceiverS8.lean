module

public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS8Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS8 : List (List Branch) :=
  receiverS8Part0 ++
  receiverS8Part1 ++
  receiverS8Part2 ++
  receiverS8Part3 ++
  receiverS8Part4 ++
  receiverS8Part5 ++
  receiverS8Part6 ++
  receiverS8Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS8_ok : receiverS8.all
    (fun block => block.all (branchOK ⟨1, 49⟩ ⟨73, 159⟩)) = true := by
  simp [receiverS8, List.all_append, receiverS8Part0_ok,
    receiverS8Part1_ok,
    receiverS8Part2_ok,
    receiverS8Part3_ok,
    receiverS8Part4_ok,
    receiverS8Part5_ok,
    receiverS8Part6_ok,
    receiverS8Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS8_cover : receiverS8.all (blockOK 13) = true := by
  simp [receiverS8, List.all_append, receiverS8Part0_cover,
    receiverS8Part1_cover,
    receiverS8Part2_cover,
    receiverS8Part3_cover,
    receiverS8Part4_cover,
    receiverS8Part5_cover,
    receiverS8Part6_cover,
    receiverS8Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS8_domain : domainOK 13 receiverS8 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS8_table : tableOK ⟨1, 49⟩ ⟨73, 159⟩ receiverS8 = true := by
  simp only [tableOK, receiverS8_domain, receiverS8_cover, receiverS8_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
