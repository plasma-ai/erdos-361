module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk312Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk312_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10699, 1279999⟩, ⟨107, 12799⟩⟩ claim5Chunk312Tree = true := by decide +kernel

theorem claim5Chunk312 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10699, 1279999⟩, ⟨107, 12799⟩⟩ .five :=
  tree_sound claim5Chunk312_ok

private def claim5Chunk313Tree : Tree :=
  (.scale ⟨5351, 639999⟩
    (.scale ⟨10701, 1279999⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩)))
    (.scale ⟨10703, 1279999⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk313_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨107, 12799⟩, ⟨669, 79999⟩⟩ claim5Chunk313Tree = true := by decide +kernel

theorem claim5Chunk313 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨107, 12799⟩, ⟨669, 79999⟩⟩ .five :=
  tree_sound claim5Chunk313_ok

private def claim5Chunk314Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk314_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1337, 159999⟩, ⟨669, 79999⟩⟩ claim5Chunk314Tree = true := by decide +kernel

theorem claim5Chunk314 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1337, 159999⟩, ⟨669, 79999⟩⟩ .five :=
  tree_sound claim5Chunk314_ok

private def claim5Chunk315Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2677, 319999⟩
      (.scale ⟨5353, 639999⟩
        (.scale ⟨2141, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10707, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨1071, 127999⟩
        (.scale ⟨10709, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10711, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk315_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨669, 79999⟩, ⟨1339, 159999⟩⟩ claim5Chunk315Tree = true := by decide +kernel

theorem claim5Chunk315 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨669, 79999⟩, ⟨1339, 159999⟩⟩ .five :=
  tree_sound claim5Chunk315_ok

private def claim5Chunk316Tree : Tree :=
  (.scale ⟨10713, 1279999⟩
    (.cutoff ⟨7067, 16799⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.leaf ⟨41, .unshifted, false, false⟩))
    (.cutoff ⟨7067, 16799⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.leaf ⟨41, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk316_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1339, 159999⟩, ⟨5357, 639999⟩⟩ claim5Chunk316Tree = true := by decide +kernel

theorem claim5Chunk316 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1339, 159999⟩, ⟨5357, 639999⟩⟩ .five :=
  tree_sound claim5Chunk316_ok

private def claim5Chunk317Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk317_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5357, 639999⟩, ⟨2143, 255999⟩⟩ claim5Chunk317Tree = true := by decide +kernel

theorem claim5Chunk317 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5357, 639999⟩, ⟨2143, 255999⟩⟩ .five :=
  tree_sound claim5Chunk317_ok

end Erdos361.Certificates.Row23Windows
