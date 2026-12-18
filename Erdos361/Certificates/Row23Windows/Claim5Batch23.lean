module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk138Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨841, 102399⟩
      (.scale ⟨42049, 5119999⟩
        (.scale ⟨84097, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84099, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨42051, 5119999⟩
        (.scale ⟨84101, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84103, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk138_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨10513, 1279999⟩⟩ claim5Chunk138Tree = true := by decide +kernel

theorem claim5Chunk138 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨657, 79999⟩, ⟨10513, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk138_ok

private def claim5Chunk139Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21027, 2559999⟩
      (.scale ⟨42053, 5119999⟩
        (.scale ⟨16821, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84107, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨8411, 1023999⟩
        (.scale ⟨84109, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84111, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk139_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10513, 1279999⟩, ⟨5257, 639999⟩⟩ claim5Chunk139Tree = true := by decide +kernel

theorem claim5Chunk139 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10513, 1279999⟩, ⟨5257, 639999⟩⟩ .five :=
  tree_sound claim5Chunk139_ok

private def claim5Chunk140Tree : Tree :=
  (.scale ⟨2103, 255999⟩
    (.cutoff ⟨2363, 5599⟩
      (.scale ⟨21029, 2559999⟩
        (.scale ⟨42057, 5119999⟩
          (.scale ⟨84113, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.scale ⟨16823, 2047999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))))
        (.scale ⟨42059, 5119999⟩
          (.scale ⟨84117, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.scale ⟨84119, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))))
      (.leaf ⟨42, .unshifted, false, false⟩))
    (.cutoff ⟨2363, 5599⟩
      (.scale ⟨21031, 2559999⟩
        (.scale ⟨42061, 5119999⟩
          (.scale ⟨84121, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.scale ⟨84123, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))))
        (.scale ⟨42063, 5119999⟩
          (.scale ⟨673, 81919⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.leaf ⟨41, .length, false, false⟩)))
      (.leaf ⟨42, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk140_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5257, 639999⟩, ⟨2629, 319999⟩⟩ claim5Chunk140Tree = true := by decide +kernel

theorem claim5Chunk140 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5257, 639999⟩, ⟨2629, 319999⟩⟩ .five :=
  tree_sound claim5Chunk140_ok

private def claim5Chunk141Tree : Tree :=
  (.scale ⟨5259, 639999⟩
    (.scale ⟨10517, 1279999⟩
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨41, .length, false, false⟩)
        (.leaf ⟨42, .unshifted, false, false⟩))
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨41, .length, false, false⟩)
        (.leaf ⟨42, .unshifted, false, false⟩)))
    (.scale ⟨10519, 1279999⟩
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨41, .length, false, false⟩)
        (.leaf ⟨42, .unshifted, false, false⟩))
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨41, .length, false, false⟩)
        (.leaf ⟨42, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk141_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2629, 319999⟩, ⟨263, 31999⟩⟩ claim5Chunk141Tree = true := by decide +kernel

theorem claim5Chunk141 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2629, 319999⟩, ⟨263, 31999⟩⟩ .five :=
  tree_sound claim5Chunk141_ok

private def claim5Chunk142Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨2631, 319999⟩
      (.scale ⟨5261, 639999⟩
        (.scale ⟨10521, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10523, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨5263, 639999⟩
        (.scale ⟨421, 51199⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10527, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk142_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨263, 31999⟩, ⟨329, 39999⟩⟩ claim5Chunk142Tree = true := by decide +kernel

theorem claim5Chunk142 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨263, 31999⟩, ⟨329, 39999⟩⟩ .five :=
  tree_sound claim5Chunk142_ok

private def claim5Chunk143Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨2633, 319999⟩
      (.scale ⟨1053, 127999⟩
        (.scale ⟨10529, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10531, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨5267, 639999⟩
        (.scale ⟨10533, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨2107, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk143_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨329, 39999⟩, ⟨1317, 159999⟩⟩ claim5Chunk143Tree = true := by decide +kernel

theorem claim5Chunk143 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨329, 39999⟩, ⟨1317, 159999⟩⟩ .five :=
  tree_sound claim5Chunk143_ok

end Erdos361.Certificates.Row23Windows
