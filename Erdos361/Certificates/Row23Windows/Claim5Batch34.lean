module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk204Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170829, 20479999⟩
      (.scale ⟨341657, 40959999⟩
        (.scale ⟨683313, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136663, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341659, 40959999⟩
        (.scale ⟨683317, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683319, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk204_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42707, 5119999⟩, ⟨17083, 2047999⟩⟩ claim5Chunk204Tree = true := by decide +kernel

theorem claim5Chunk204 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42707, 5119999⟩, ⟨17083, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk204_ok

private def claim5Chunk205Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170831, 20479999⟩
      (.scale ⟨341661, 40959999⟩
        (.scale ⟨683321, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683323, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341663, 40959999⟩
        (.scale ⟨27333, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683327, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk205_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17083, 2047999⟩, ⟨10677, 1279999⟩⟩ claim5Chunk205Tree = true := by decide +kernel

theorem claim5Chunk205 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17083, 2047999⟩, ⟨10677, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk205_ok

private def claim5Chunk206Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk206_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2669, 319999⟩, ⟨10677, 1279999⟩⟩ claim5Chunk206Tree = true := by decide +kernel

theorem claim5Chunk206 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2669, 319999⟩, ⟨10677, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk206_ok

private def claim5Chunk207Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170833, 20479999⟩
      (.scale ⟨68333, 8191999⟩
        (.scale ⟨683329, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683331, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341667, 40959999⟩
        (.scale ⟨683333, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136667, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk207_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10677, 1279999⟩, ⟨85417, 10239999⟩⟩ claim5Chunk207Tree = true := by decide +kernel

theorem claim5Chunk207 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10677, 1279999⟩, ⟨85417, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk207_ok

private def claim5Chunk208Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34167, 4095999⟩
      (.scale ⟨341669, 40959999⟩
        (.scale ⟨683337, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683339, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341671, 40959999⟩
        (.scale ⟨683341, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683343, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk208_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85417, 10239999⟩, ⟨42709, 5119999⟩⟩ claim5Chunk208Tree = true := by decide +kernel

theorem claim5Chunk208 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85417, 10239999⟩, ⟨42709, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk208_ok

private def claim5Chunk209Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170837, 20479999⟩
      (.scale ⟨341673, 40959999⟩
        (.scale ⟨136669, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683347, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨13667, 1638399⟩
        (.scale ⟨683349, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683351, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk209_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42709, 5119999⟩, ⟨85419, 10239999⟩⟩ claim5Chunk209Tree = true := by decide +kernel

theorem claim5Chunk209 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42709, 5119999⟩, ⟨85419, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk209_ok

end Erdos361.Certificates.Row23Windows
