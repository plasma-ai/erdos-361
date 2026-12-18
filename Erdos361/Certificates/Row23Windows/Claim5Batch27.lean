module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk162Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170753, 20479999⟩
      (.scale ⟨68301, 8191999⟩
        (.scale ⟨683009, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683011, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341507, 40959999⟩
        (.scale ⟨683013, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136603, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk162_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨667, 79999⟩, ⟨85377, 10239999⟩⟩ claim5Chunk162Tree = true := by decide +kernel

theorem claim5Chunk162 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨667, 79999⟩, ⟨85377, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk162_ok

private def claim5Chunk163Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34151, 4095999⟩
      (.scale ⟨341509, 40959999⟩
        (.scale ⟨683017, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683019, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341511, 40959999⟩
        (.scale ⟨683021, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683023, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk163_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85377, 10239999⟩, ⟨42689, 5119999⟩⟩ claim5Chunk163Tree = true := by decide +kernel

theorem claim5Chunk163 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85377, 10239999⟩, ⟨42689, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk163_ok

private def claim5Chunk164Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170757, 20479999⟩
      (.scale ⟨341513, 40959999⟩
        (.scale ⟨27321, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683027, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68303, 8191999⟩
        (.scale ⟨683029, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683031, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk164_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42689, 5119999⟩, ⟨85379, 10239999⟩⟩ claim5Chunk164Tree = true := by decide +kernel

theorem claim5Chunk164 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42689, 5119999⟩, ⟨85379, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk164_ok

private def claim5Chunk165Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170759, 20479999⟩
      (.scale ⟨341517, 40959999⟩
        (.scale ⟨683033, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136607, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341519, 40959999⟩
        (.scale ⟨683037, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683039, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk165_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85379, 10239999⟩, ⟨4269, 511999⟩⟩ claim5Chunk165Tree = true := by decide +kernel

theorem claim5Chunk165 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85379, 10239999⟩, ⟨4269, 511999⟩⟩ .five :=
  tree_sound claim5Chunk165_ok

private def claim5Chunk166Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170761, 20479999⟩
      (.scale ⟨341521, 40959999⟩
        (.scale ⟨683041, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683043, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341523, 40959999⟩
        (.scale ⟨136609, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683047, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk166_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4269, 511999⟩, ⟨85381, 10239999⟩⟩ claim5Chunk166Tree = true := by decide +kernel

theorem claim5Chunk166 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4269, 511999⟩, ⟨85381, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk166_ok

private def claim5Chunk167Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170763, 20479999⟩
      (.scale ⟨13661, 1638399⟩
        (.scale ⟨683049, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683051, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341527, 40959999⟩
        (.scale ⟨683053, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136611, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk167_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85381, 10239999⟩, ⟨42691, 5119999⟩⟩ claim5Chunk167Tree = true := by decide +kernel

theorem claim5Chunk167 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85381, 10239999⟩, ⟨42691, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk167_ok

end Erdos361.Certificates.Row23Windows
