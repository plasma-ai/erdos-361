module

public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part0
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part1
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part2
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part3
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part4
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part5
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part6
public import Erdos361.Certificates.Row6PairCap.ReceiverS4Part7

/-! # Row 6 order-thirteen receiver table (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Erdos361.Certificates.Cert6C (Branch blockOK domainOK)

/-- All half-support blocks of the class. -/
def receiverS4 : List (List Branch) :=
  receiverS4Part0 ++
  receiverS4Part1 ++
  receiverS4Part2 ++
  receiverS4Part3 ++
  receiverS4Part4 ++
  receiverS4Part5 ++
  receiverS4Part6 ++
  receiverS4Part7

/-- All branches of the class pass the receiver bound. -/
theorem receiverS4_ok : receiverS4.all
    (fun block => block.all (branchOK ⟨11671, 962999⟩ ⟨9, 19⟩)) = true := by
  simp [receiverS4, List.all_append, receiverS4Part0_ok,
    receiverS4Part1_ok,
    receiverS4Part2_ok,
    receiverS4Part3_ok,
    receiverS4Part4_ok,
    receiverS4Part5_ok,
    receiverS4Part6_ok,
    receiverS4Part7_ok]

/-- Every block covers all eligible subsets of its own half support. -/
theorem receiverS4_cover : receiverS4.all (blockOK 13) = true := by
  simp [receiverS4, List.all_append, receiverS4Part0_cover,
    receiverS4Part1_cover,
    receiverS4Part2_cover,
    receiverS4Part3_cover,
    receiverS4Part4_cover,
    receiverS4Part5_cover,
    receiverS4Part6_cover,
    receiverS4Part7_cover]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The blocks cover every half support. -/
theorem receiverS4_domain : domainOK 13 receiverS4 = true := by
  decide +kernel

/-- The table of the class passes. -/
theorem receiverS4_table : tableOK ⟨11671, 962999⟩ ⟨9, 19⟩ receiverS4 = true := by
  simp only [tableOK, receiverS4_domain, receiverS4_cover, receiverS4_ok, Bool.and_self]

end Erdos361.Certificates.Row6PairCap
