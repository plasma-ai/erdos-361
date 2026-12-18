module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk240Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21363, 2559999⟩
      (.scale ⟨1709, 204799⟩
        (.scale ⟨85449, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85451, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42727, 5119999⟩
        (.scale ⟨85453, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17091, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk240_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10681, 1279999⟩, ⟨5341, 639999⟩⟩ claim5Chunk240Tree = true := by decide +kernel

theorem claim5Chunk240 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10681, 1279999⟩, ⟨5341, 639999⟩⟩ .five :=
  tree_sound claim5Chunk240_ok

private def claim5Chunk241Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨4273, 511999⟩
      (.scale ⟨42729, 5119999⟩
        (.scale ⟨85457, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85459, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42731, 5119999⟩
        (.scale ⟨85461, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85463, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk241_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5341, 639999⟩, ⟨10683, 1279999⟩⟩ claim5Chunk241Tree = true := by decide +kernel

theorem claim5Chunk241 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5341, 639999⟩, ⟨10683, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk241_ok

private def claim5Chunk242Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21367, 2559999⟩
      (.scale ⟨42733, 5119999⟩
        (.scale ⟨17093, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85467, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8547, 1023999⟩
        (.scale ⟨85469, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85471, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk242_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10683, 1279999⟩, ⟨2671, 319999⟩⟩ claim5Chunk242Tree = true := by decide +kernel

theorem claim5Chunk242 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10683, 1279999⟩, ⟨2671, 319999⟩⟩ .five :=
  tree_sound claim5Chunk242_ok

private def claim5Chunk243Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21369, 2559999⟩
      (.scale ⟨42737, 5119999⟩
        (.scale ⟨85473, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨3419, 409599⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42739, 5119999⟩
        (.scale ⟨85477, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85479, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk243_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2671, 319999⟩, ⟨2137, 255999⟩⟩ claim5Chunk243Tree = true := by decide +kernel

theorem claim5Chunk243 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2671, 319999⟩, ⟨2137, 255999⟩⟩ .five :=
  tree_sound claim5Chunk243_ok

private def claim5Chunk244Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21371, 2559999⟩
      (.scale ⟨42741, 5119999⟩
        (.scale ⟨85481, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85483, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42743, 5119999⟩
        (.scale ⟨17097, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85487, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk244_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2137, 255999⟩, ⟨5343, 639999⟩⟩ claim5Chunk244Tree = true := by decide +kernel

theorem claim5Chunk244 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2137, 255999⟩, ⟨5343, 639999⟩⟩ .five :=
  tree_sound claim5Chunk244_ok

private def claim5Chunk245Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21373, 2559999⟩
      (.scale ⟨8549, 1023999⟩
        (.scale ⟨85489, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85491, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42747, 5119999⟩
        (.scale ⟨85493, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17099, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk245_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5343, 639999⟩, ⟨10687, 1279999⟩⟩ claim5Chunk245Tree = true := by decide +kernel

theorem claim5Chunk245 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5343, 639999⟩, ⟨10687, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk245_ok

end Erdos361.Certificates.Row23Windows
