module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk060Tree : Tree :=
  (.leaf ⟨43, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk060_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨63, 7999⟩, ⟨79, 9999⟩⟩ claim5Chunk060Tree = true := by decide +kernel

theorem claim5Chunk060 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨63, 7999⟩, ⟨79, 9999⟩⟩ .five :=
  tree_sound claim5Chunk060_ok

private def claim5Chunk061Tree : Tree :=
  (.scale ⟨317, 39999⟩
    (.scale ⟨633, 79999⟩
      (.scale ⟨253, 31999⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.leaf ⟨43, .length, false, false⟩)))
      (.scale ⟨1267, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.leaf ⟨43, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.leaf ⟨43, .length, false, false⟩))))
    (.scale ⟨127, 15999⟩
      (.scale ⟨1269, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.leaf ⟨43, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.leaf ⟨43, .length, false, false⟩)))
      (.leaf ⟨43, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk061_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨79, 9999⟩, ⟨159, 19999⟩⟩ claim5Chunk061Tree = true := by decide +kernel

theorem claim5Chunk061 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨79, 9999⟩, ⟨159, 19999⟩⟩ .five :=
  tree_sound claim5Chunk061_ok

private def claim5Chunk062Tree : Tree :=
  (.leaf ⟨43, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk062_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨1273, 159999⟩⟩ claim5Chunk062Tree = true := by decide +kernel

theorem claim5Chunk062 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨159, 19999⟩, ⟨1273, 159999⟩⟩ .five :=
  tree_sound claim5Chunk062_ok

private def claim5Chunk063Tree : Tree :=
  (.scale ⟨2037, 255999⟩
    (.leaf ⟨43, .unshifted, false, false⟩)
    (.cutoff ⟨7067, 16799⟩
      (.scale ⟨20371, 2559999⟩
        (.scale ⟨40741, 5119999⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.scale ⟨81483, 10239999⟩
            (.cutoff ⟨14123, 33599⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩))
            (.cutoff ⟨14123, 33599⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩))))
        (.scale ⟨40743, 5119999⟩
          (.scale ⟨16297, 2047999⟩
            (.cutoff ⟨14123, 33599⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩))
            (.cutoff ⟨14123, 33599⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩)))
          (.scale ⟨81487, 10239999⟩
            (.cutoff ⟨14123, 33599⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩))
            (.cutoff ⟨14123, 33599⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩)))))
      (.leaf ⟨43, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk063_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1273, 159999⟩, ⟨5093, 639999⟩⟩ claim5Chunk063Tree = true := by decide +kernel

theorem claim5Chunk063 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1273, 159999⟩, ⟨5093, 639999⟩⟩ .five :=
  tree_sound claim5Chunk063_ok

private def claim5Chunk064Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20373, 2559999⟩
      (.scale ⟨8149, 1023999⟩
        (.scale ⟨81489, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81491, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨40747, 5119999⟩
        (.scale ⟨81493, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨16299, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk064_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5093, 639999⟩, ⟨10187, 1279999⟩⟩ claim5Chunk064Tree = true := by decide +kernel

theorem claim5Chunk064 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5093, 639999⟩, ⟨10187, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk064_ok

private def claim5Chunk065Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨163, 20479⟩
      (.scale ⟨40749, 5119999⟩
        (.scale ⟨81497, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81499, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨40751, 5119999⟩
        (.scale ⟨81501, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81503, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk065_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10187, 1279999⟩, ⟨2547, 319999⟩⟩ claim5Chunk065Tree = true := by decide +kernel

theorem claim5Chunk065 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10187, 1279999⟩, ⟨2547, 319999⟩⟩ .five :=
  tree_sound claim5Chunk065_ok

end Erdos361.Certificates.Row23Windows
