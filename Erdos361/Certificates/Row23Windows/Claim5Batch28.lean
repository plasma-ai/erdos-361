module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk168Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34153, 4095999⟩
      (.scale ⟨341529, 40959999⟩
        (.scale ⟨683057, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683059, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341531, 40959999⟩
        (.scale ⟨683061, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683063, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk168_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42691, 5119999⟩, ⟨85383, 10239999⟩⟩ claim5Chunk168Tree = true := by decide +kernel

theorem claim5Chunk168 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42691, 5119999⟩, ⟨85383, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk168_ok

private def claim5Chunk169Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170767, 20479999⟩
      (.scale ⟨341533, 40959999⟩
        (.scale ⟨136613, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683067, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68307, 8191999⟩
        (.scale ⟨683069, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683071, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk169_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85383, 10239999⟩, ⟨10673, 1279999⟩⟩ claim5Chunk169Tree = true := by decide +kernel

theorem claim5Chunk169 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85383, 10239999⟩, ⟨10673, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk169_ok

private def claim5Chunk170Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk170_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨667, 79999⟩, ⟨10673, 1279999⟩⟩ claim5Chunk170Tree = true := by decide +kernel

theorem claim5Chunk170 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨667, 79999⟩, ⟨10673, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk170_ok

private def claim5Chunk171Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170769, 20479999⟩
      (.scale ⟨341537, 40959999⟩
        (.scale ⟨683073, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨27323, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341539, 40959999⟩
        (.scale ⟨683077, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683079, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk171_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10673, 1279999⟩, ⟨17077, 2047999⟩⟩ claim5Chunk171Tree = true := by decide +kernel

theorem claim5Chunk171 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10673, 1279999⟩, ⟨17077, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk171_ok

private def claim5Chunk172Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170771, 20479999⟩
      (.scale ⟨341541, 40959999⟩
        (.scale ⟨683081, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683083, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341543, 40959999⟩
        (.scale ⟨136617, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683087, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk172_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17077, 2047999⟩, ⟨42693, 5119999⟩⟩ claim5Chunk172Tree = true := by decide +kernel

theorem claim5Chunk172 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17077, 2047999⟩, ⟨42693, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk172_ok

private def claim5Chunk173Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170773, 20479999⟩
      (.scale ⟨68309, 8191999⟩
        (.scale ⟨683089, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683091, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341547, 40959999⟩
        (.scale ⟨683093, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136619, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk173_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42693, 5119999⟩, ⟨85387, 10239999⟩⟩ claim5Chunk173Tree = true := by decide +kernel

theorem claim5Chunk173 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42693, 5119999⟩, ⟨85387, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk173_ok

end Erdos361.Certificates.Row23Windows
