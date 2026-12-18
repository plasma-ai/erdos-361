module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk174Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨6831, 819199⟩
      (.scale ⟨341549, 40959999⟩
        (.scale ⟨683097, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683099, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341551, 40959999⟩
        (.scale ⟨683101, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683103, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk174_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85387, 10239999⟩, ⟨21347, 2559999⟩⟩ claim5Chunk174Tree = true := by decide +kernel

theorem claim5Chunk174 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85387, 10239999⟩, ⟨21347, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk174_ok

private def claim5Chunk175Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170777, 20479999⟩
      (.scale ⟨341553, 40959999⟩
        (.scale ⟨136621, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683107, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68311, 8191999⟩
        (.scale ⟨683109, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683111, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk175_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21347, 2559999⟩, ⟨85389, 10239999⟩⟩ claim5Chunk175Tree = true := by decide +kernel

theorem claim5Chunk175 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21347, 2559999⟩, ⟨85389, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk175_ok

private def claim5Chunk176Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170779, 20479999⟩
      (.scale ⟨341557, 40959999⟩
        (.scale ⟨683113, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136623, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341559, 40959999⟩
        (.scale ⟨683117, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683119, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk176_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85389, 10239999⟩, ⟨8539, 1023999⟩⟩ claim5Chunk176Tree = true := by decide +kernel

theorem claim5Chunk176 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85389, 10239999⟩, ⟨8539, 1023999⟩⟩ .five :=
  tree_sound claim5Chunk176_ok

private def claim5Chunk177Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170781, 20479999⟩
      (.scale ⟨341561, 40959999⟩
        (.scale ⟨683121, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683123, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341563, 40959999⟩
        (.scale ⟨1093, 131071⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683127, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk177_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8539, 1023999⟩, ⟨85391, 10239999⟩⟩ claim5Chunk177Tree = true := by decide +kernel

theorem claim5Chunk177 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8539, 1023999⟩, ⟨85391, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk177_ok

private def claim5Chunk178Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170783, 20479999⟩
      (.scale ⟨68313, 8191999⟩
        (.scale ⟨683129, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683131, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341567, 40959999⟩
        (.scale ⟨683133, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136627, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk178_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85391, 10239999⟩, ⟨5337, 639999⟩⟩ claim5Chunk178Tree = true := by decide +kernel

theorem claim5Chunk178 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85391, 10239999⟩, ⟨5337, 639999⟩⟩ .five :=
  tree_sound claim5Chunk178_ok

private def claim5Chunk179Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk179_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10673, 1279999⟩, ⟨5337, 639999⟩⟩ claim5Chunk179Tree = true := by decide +kernel

theorem claim5Chunk179 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10673, 1279999⟩, ⟨5337, 639999⟩⟩ .five :=
  tree_sound claim5Chunk179_ok

end Erdos361.Certificates.Row23Windows
