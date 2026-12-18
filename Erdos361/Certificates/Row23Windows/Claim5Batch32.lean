module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk192Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170807, 20479999⟩
      (.scale ⟨341613, 40959999⟩
        (.scale ⟨27329, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683227, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68323, 8191999⟩
        (.scale ⟨683229, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683231, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk192_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85403, 10239999⟩, ⟨21351, 2559999⟩⟩ claim5Chunk192Tree = true := by decide +kernel

theorem claim5Chunk192 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85403, 10239999⟩, ⟨21351, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk192_ok

private def claim5Chunk193Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170809, 20479999⟩
      (.scale ⟨341617, 40959999⟩
        (.scale ⟨683233, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136647, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341619, 40959999⟩
        (.scale ⟨683237, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683239, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk193_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21351, 2559999⟩, ⟨17081, 2047999⟩⟩ claim5Chunk193Tree = true := by decide +kernel

theorem claim5Chunk193 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21351, 2559999⟩, ⟨17081, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk193_ok

private def claim5Chunk194Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170811, 20479999⟩
      (.scale ⟨341621, 40959999⟩
        (.scale ⟨683241, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683243, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341623, 40959999⟩
        (.scale ⟨136649, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683247, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk194_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17081, 2047999⟩, ⟨42703, 5119999⟩⟩ claim5Chunk194Tree = true := by decide +kernel

theorem claim5Chunk194 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17081, 2047999⟩, ⟨42703, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk194_ok

private def claim5Chunk195Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170813, 20479999⟩
      (.scale ⟨2733, 327679⟩
        (.scale ⟨683249, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683251, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341627, 40959999⟩
        (.scale ⟨683253, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136651, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk195_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42703, 5119999⟩, ⟨85407, 10239999⟩⟩ claim5Chunk195Tree = true := by decide +kernel

theorem claim5Chunk195 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42703, 5119999⟩, ⟨85407, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk195_ok

private def claim5Chunk196Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34163, 4095999⟩
      (.scale ⟨341629, 40959999⟩
        (.scale ⟨683257, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683259, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341631, 40959999⟩
        (.scale ⟨683261, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683263, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk196_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85407, 10239999⟩, ⟨2669, 319999⟩⟩ claim5Chunk196Tree = true := by decide +kernel

theorem claim5Chunk196 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85407, 10239999⟩, ⟨2669, 319999⟩⟩ .five :=
  tree_sound claim5Chunk196_ok

private def claim5Chunk197Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk197_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨427, 51199⟩, ⟨2669, 319999⟩⟩ claim5Chunk197Tree = true := by decide +kernel

theorem claim5Chunk197 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨427, 51199⟩, ⟨2669, 319999⟩⟩ .five :=
  tree_sound claim5Chunk197_ok

end Erdos361.Certificates.Row23Windows
