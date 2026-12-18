module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk084Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨2569, 319999⟩
      (.scale ⟨5137, 639999⟩
        (.scale ⟨10273, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨411, 51199⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5139, 639999⟩
        (.scale ⟨10277, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10279, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk084_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨321, 39999⟩, ⟨257, 31999⟩⟩ claim5Chunk084Tree = true := by decide +kernel

theorem claim5Chunk084 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨321, 39999⟩, ⟨257, 31999⟩⟩ .five :=
  tree_sound claim5Chunk084_ok

private def claim5Chunk085Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨2571, 319999⟩
      (.scale ⟨5141, 639999⟩
        (.scale ⟨10281, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10283, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5143, 639999⟩
        (.scale ⟨2057, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10287, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk085_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 31999⟩, ⟨643, 79999⟩⟩ claim5Chunk085Tree = true := by decide +kernel

theorem claim5Chunk085 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 31999⟩, ⟨643, 79999⟩⟩ .five :=
  tree_sound claim5Chunk085_ok

private def claim5Chunk086Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨2573, 319999⟩
      (.scale ⟨1029, 127999⟩
        (.scale ⟨10289, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10291, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5147, 639999⟩
        (.scale ⟨10293, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨2059, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk086_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨643, 79999⟩, ⟨1287, 159999⟩⟩ claim5Chunk086Tree = true := by decide +kernel

theorem claim5Chunk086 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨643, 79999⟩, ⟨1287, 159999⟩⟩ .five :=
  tree_sound claim5Chunk086_ok

private def claim5Chunk087Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨103, 12799⟩
      (.scale ⟨5149, 639999⟩
        (.scale ⟨10297, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10299, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5151, 639999⟩
        (.scale ⟨10301, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10303, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk087_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1287, 159999⟩, ⟨161, 19999⟩⟩ claim5Chunk087Tree = true := by decide +kernel

theorem claim5Chunk087 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1287, 159999⟩, ⟨161, 19999⟩⟩ .five :=
  tree_sound claim5Chunk087_ok

private def claim5Chunk088Tree : Tree :=
  (.scale ⟨323, 39999⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨647, 79999⟩
      (.leaf ⟨42, .length, false, false⟩)
      (.scale ⟨259, 31999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨42, .unshifted, false, false⟩)
          (.leaf ⟨42, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨42, .unshifted, false, false⟩)
          (.leaf ⟨42, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk088_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨161, 19999⟩, ⟨81, 9999⟩⟩ claim5Chunk088Tree = true := by decide +kernel

theorem claim5Chunk088 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨161, 19999⟩, ⟨81, 9999⟩⟩ .five :=
  tree_sound claim5Chunk088_ok

private def claim5Chunk089Tree : Tree :=
  (.scale ⟨649, 79999⟩
    (.scale ⟨1297, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .unshifted, false, false⟩)
        (.leaf ⟨42, .length, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .unshifted, false, false⟩)
        (.leaf ⟨42, .length, false, false⟩)))
    (.scale ⟨1299, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .unshifted, false, false⟩)
        (.leaf ⟨42, .length, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .unshifted, false, false⟩)
        (.leaf ⟨42, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk089_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨81, 9999⟩, ⟨13, 1599⟩⟩ claim5Chunk089Tree = true := by decide +kernel

theorem claim5Chunk089 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨81, 9999⟩, ⟨13, 1599⟩⟩ .five :=
  tree_sound claim5Chunk089_ok

end Erdos361.Certificates.Row23Windows
