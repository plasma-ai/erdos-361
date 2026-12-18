module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk378Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171811, 20479999⟩
      (.scale ⟨343621, 40959999⟩
        (.scale ⟨687241, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687243, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨343623, 40959999⟩
        (.scale ⟨137449, 16383999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687247, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk378_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨17181, 2047999⟩, ⟨42953, 5119999⟩⟩ claim5Chunk378Tree = true := by decide +kernel

theorem claim5Chunk378 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨17181, 2047999⟩, ⟨42953, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk378_ok

private def claim5Chunk379Tree : Tree :=
  (.scale ⟨85907, 10239999⟩
    (.cutoff ⟨943, 2239⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨171813, 20479999⟩
        (.scale ⟨2749, 327679⟩
          (.scale ⟨687249, 81919999⟩
            (.cutoff ⟨4043, 9599⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.leaf ⟨40, .length, false, false⟩))
          (.leaf ⟨40, .length, false, false⟩))
        (.leaf ⟨40, .length, false, false⟩)))
    (.leaf ⟨40, .length, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk379_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42953, 5119999⟩, ⟨21477, 2559999⟩⟩ claim5Chunk379Tree = true := by decide +kernel

theorem claim5Chunk379 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42953, 5119999⟩, ⟨21477, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk379_ok

private def claim5Chunk380Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk380_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21477, 2559999⟩, ⟨10739, 1279999⟩⟩ claim5Chunk380Tree = true := by decide +kernel

theorem claim5Chunk380 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21477, 2559999⟩, ⟨10739, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk380_ok

private def claim5Chunk381Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk381_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10739, 1279999⟩, ⟨537, 63999⟩⟩ claim5Chunk381Tree = true := by decide +kernel

theorem claim5Chunk381 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10739, 1279999⟩, ⟨537, 63999⟩⟩ .five :=
  tree_sound claim5Chunk381_ok

private def claim5Chunk382Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk382_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨537, 63999⟩, ⟨1343, 159999⟩⟩ claim5Chunk382Tree = true := by decide +kernel

theorem claim5Chunk382 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨537, 63999⟩, ⟨1343, 159999⟩⟩ .five :=
  tree_sound claim5Chunk382_ok

private def claim5Chunk383Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk383_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨671, 79999⟩, ⟨1343, 159999⟩⟩ claim5Chunk383Tree = true := by decide +kernel

theorem claim5Chunk383 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨671, 79999⟩, ⟨1343, 159999⟩⟩ .five :=
  tree_sound claim5Chunk383_ok

end Erdos361.Certificates.Row23Windows
