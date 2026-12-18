module

public import Erdos361.Certificates.T4Receivers.Cells51a
public import Erdos361.Certificates.T4Receivers.Cells51b

/-! # Order-51 receiver cell inventory (generated) -/

@[expose] public section

namespace Erdos361.Certificates.T4Receivers

/-- The full order-51 receiver pair inventory. -/
def pairTrees51 : List (Pair × Tree) := pairTrees51a ++ pairTrees51b

/-- The two shards give a checked certificate for every listed order-51 pair. -/
theorem pairTrees51_checked :
    pairTrees51.all (fun (ab, t) => treeOK 51 ab root t) = true := by
  simp only [pairTrees51, List.all_append, pairTrees51a_checked, pairTrees51b_checked, Bool.true_and]

end Erdos361.Certificates.T4Receivers
