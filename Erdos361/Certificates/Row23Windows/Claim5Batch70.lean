module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk420Tree : Tree :=
  (.scale ⟨17, 1999⟩
    (.scale ⟨339, 39999⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨679, 79999⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.scale ⟨1359, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩)))))
    (.scale ⟨213, 24999⟩
      (.scale ⟨851, 99999⟩
        (.scale ⟨1701, 199999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩)))
        (.scale ⟨1703, 199999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩))))
      (.scale ⟨853, 99999⟩
        (.scale ⟨341, 39999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨40, .length, false, false⟩))
          (.leaf ⟨40, .unshifted, false, false⟩))
        (.leaf ⟨40, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk420_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨169, 19999⟩, ⟨427, 49999⟩⟩ claim5Chunk420Tree = true := by decide +kernel

theorem claim5Chunk420 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨169, 19999⟩, ⟨427, 49999⟩⟩ .five :=
  tree_sound claim5Chunk420_ok

end Erdos361.Certificates.Row23Windows
