module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk156Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34149, 4095999⟩
      (.scale ⟨341489, 40959999⟩
        (.scale ⟨682977, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682979, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341491, 40959999⟩
        (.scale ⟨682981, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682983, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk156_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21343, 2559999⟩, ⟨85373, 10239999⟩⟩ claim5Chunk156Tree = true := by decide +kernel

theorem claim5Chunk156 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21343, 2559999⟩, ⟨85373, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk156_ok

private def claim5Chunk157Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170747, 20479999⟩
      (.scale ⟨341493, 40959999⟩
        (.scale ⟨136597, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682987, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68299, 8191999⟩
        (.scale ⟨682989, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682991, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk157_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85373, 10239999⟩, ⟨42687, 5119999⟩⟩ claim5Chunk157Tree = true := by decide +kernel

theorem claim5Chunk157 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85373, 10239999⟩, ⟨42687, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk157_ok

private def claim5Chunk158Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170749, 20479999⟩
      (.scale ⟨341497, 40959999⟩
        (.scale ⟨682993, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136599, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341499, 40959999⟩
        (.scale ⟨682997, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682999, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk158_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42687, 5119999⟩, ⟨683, 81919⟩⟩ claim5Chunk158Tree = true := by decide +kernel

theorem claim5Chunk158 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42687, 5119999⟩, ⟨683, 81919⟩⟩ .five :=
  tree_sound claim5Chunk158_ok

private def claim5Chunk159Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170751, 20479999⟩
      (.scale ⟨341501, 40959999⟩
        (.scale ⟨683001, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683003, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341503, 40959999⟩
        (.scale ⟨136601, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683007, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk159_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨683, 81919⟩, ⟨667, 79999⟩⟩ claim5Chunk159Tree = true := by decide +kernel

theorem claim5Chunk159 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨683, 81919⟩, ⟨667, 79999⟩⟩ .five :=
  tree_sound claim5Chunk159_ok

private def claim5Chunk160Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk160_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10671, 1279999⟩, ⟨667, 79999⟩⟩ claim5Chunk160Tree = true := by decide +kernel

theorem claim5Chunk160 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10671, 1279999⟩, ⟨667, 79999⟩⟩ .five :=
  tree_sound claim5Chunk160_ok

private def claim5Chunk161Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk161_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1333, 159999⟩, ⟨667, 79999⟩⟩ claim5Chunk161Tree = true := by decide +kernel

theorem claim5Chunk161 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1333, 159999⟩, ⟨667, 79999⟩⟩ .five :=
  tree_sound claim5Chunk161_ok

end Erdos361.Certificates.Row23Windows
