module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk216Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170849, 20479999⟩
      (.scale ⟨341697, 40959999⟩
        (.scale ⟨683393, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136679, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341699, 40959999⟩
        (.scale ⟨683397, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683399, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk216_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5339, 639999⟩, ⟨3417, 409599⟩⟩ claim5Chunk216Tree = true := by decide +kernel

theorem claim5Chunk216 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5339, 639999⟩, ⟨3417, 409599⟩⟩ .five :=
  tree_sound claim5Chunk216_ok

private def claim5Chunk217Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170851, 20479999⟩
      (.scale ⟨341701, 40959999⟩
        (.scale ⟨683401, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683403, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341703, 40959999⟩
        (.scale ⟨136681, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683407, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk217_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨3417, 409599⟩, ⟨42713, 5119999⟩⟩ claim5Chunk217Tree = true := by decide +kernel

theorem claim5Chunk217 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨3417, 409599⟩, ⟨42713, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk217_ok

private def claim5Chunk218Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170853, 20479999⟩
      (.scale ⟨68341, 8191999⟩
        (.scale ⟨683409, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683411, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341707, 40959999⟩
        (.scale ⟨683413, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136683, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk218_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42713, 5119999⟩, ⟨85427, 10239999⟩⟩ claim5Chunk218Tree = true := by decide +kernel

theorem claim5Chunk218 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42713, 5119999⟩, ⟨85427, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk218_ok

private def claim5Chunk219Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34171, 4095999⟩
      (.scale ⟨341709, 40959999⟩
        (.scale ⟨683417, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683419, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341711, 40959999⟩
        (.scale ⟨683421, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683423, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk219_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85427, 10239999⟩, ⟨21357, 2559999⟩⟩ claim5Chunk219Tree = true := by decide +kernel

theorem claim5Chunk219 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85427, 10239999⟩, ⟨21357, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk219_ok

private def claim5Chunk220Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170857, 20479999⟩
      (.scale ⟨341713, 40959999⟩
        (.scale ⟨27337, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683427, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68343, 8191999⟩
        (.scale ⟨683429, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683431, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk220_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21357, 2559999⟩, ⟨85429, 10239999⟩⟩ claim5Chunk220Tree = true := by decide +kernel

theorem claim5Chunk220 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21357, 2559999⟩, ⟨85429, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk220_ok

private def claim5Chunk221Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170859, 20479999⟩
      (.scale ⟨341717, 40959999⟩
        (.scale ⟨683433, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136687, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341719, 40959999⟩
        (.scale ⟨683437, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683439, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk221_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85429, 10239999⟩, ⟨8543, 1023999⟩⟩ claim5Chunk221Tree = true := by decide +kernel

theorem claim5Chunk221 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85429, 10239999⟩, ⟨8543, 1023999⟩⟩ .five :=
  tree_sound claim5Chunk221_ok

end Erdos361.Certificates.Row23Windows
