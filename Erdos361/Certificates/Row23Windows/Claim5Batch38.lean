module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk228Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170871, 20479999⟩
      (.scale ⟨341741, 40959999⟩
        (.scale ⟨683481, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683483, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341743, 40959999⟩
        (.scale ⟨136697, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683487, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk228_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17087, 2047999⟩, ⟨21359, 2559999⟩⟩ claim5Chunk228Tree = true := by decide +kernel

theorem claim5Chunk228 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17087, 2047999⟩, ⟨21359, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk228_ok

private def claim5Chunk229Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170873, 20479999⟩
      (.scale ⟨68349, 8191999⟩
        (.scale ⟨683489, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683491, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341747, 40959999⟩
        (.scale ⟨683493, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136699, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk229_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21359, 2559999⟩, ⟨85437, 10239999⟩⟩ claim5Chunk229Tree = true := by decide +kernel

theorem claim5Chunk229 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21359, 2559999⟩, ⟨85437, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk229_ok

private def claim5Chunk230Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨1367, 163839⟩
      (.scale ⟨341749, 40959999⟩
        (.scale ⟨683497, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683499, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341751, 40959999⟩
        (.scale ⟨683501, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683503, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk230_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85437, 10239999⟩, ⟨42719, 5119999⟩⟩ claim5Chunk230Tree = true := by decide +kernel

theorem claim5Chunk230 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85437, 10239999⟩, ⟨42719, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk230_ok

private def claim5Chunk231Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170877, 20479999⟩
      (.scale ⟨341753, 40959999⟩
        (.scale ⟨136701, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683507, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68351, 8191999⟩
        (.scale ⟨683509, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683511, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk231_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42719, 5119999⟩, ⟨85439, 10239999⟩⟩ claim5Chunk231Tree = true := by decide +kernel

theorem claim5Chunk231 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42719, 5119999⟩, ⟨85439, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk231_ok

private def claim5Chunk232Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170879, 20479999⟩
      (.scale ⟨341757, 40959999⟩
        (.scale ⟨683513, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136703, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341759, 40959999⟩
        (.scale ⟨683517, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683519, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk232_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85439, 10239999⟩, ⟨267, 31999⟩⟩ claim5Chunk232Tree = true := by decide +kernel

theorem claim5Chunk232 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85439, 10239999⟩, ⟨267, 31999⟩⟩ .five :=
  tree_sound claim5Chunk232_ok

private def claim5Chunk233Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk233_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10679, 1279999⟩, ⟨267, 31999⟩⟩ claim5Chunk233Tree = true := by decide +kernel

theorem claim5Chunk233 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10679, 1279999⟩, ⟨267, 31999⟩⟩ .five :=
  tree_sound claim5Chunk233_ok

end Erdos361.Certificates.Row23Windows
