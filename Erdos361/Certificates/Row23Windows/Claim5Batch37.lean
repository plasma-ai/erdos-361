module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk222Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170861, 20479999⟩
      (.scale ⟨341721, 40959999⟩
        (.scale ⟨683441, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683443, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341723, 40959999⟩
        (.scale ⟨136689, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683447, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk222_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8543, 1023999⟩, ⟨85431, 10239999⟩⟩ claim5Chunk222Tree = true := by decide +kernel

theorem claim5Chunk222 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8543, 1023999⟩, ⟨85431, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk222_ok

private def claim5Chunk223Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170863, 20479999⟩
      (.scale ⟨13669, 1638399⟩
        (.scale ⟨683449, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683451, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341727, 40959999⟩
        (.scale ⟨683453, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136691, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk223_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85431, 10239999⟩, ⟨10679, 1279999⟩⟩ claim5Chunk223Tree = true := by decide +kernel

theorem claim5Chunk223 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85431, 10239999⟩, ⟨10679, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk223_ok

private def claim5Chunk224Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk224_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5339, 639999⟩, ⟨10679, 1279999⟩⟩ claim5Chunk224Tree = true := by decide +kernel

theorem claim5Chunk224 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5339, 639999⟩, ⟨10679, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk224_ok

private def claim5Chunk225Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34173, 4095999⟩
      (.scale ⟨341729, 40959999⟩
        (.scale ⟨683457, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683459, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341731, 40959999⟩
        (.scale ⟨683461, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683463, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk225_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10679, 1279999⟩, ⟨85433, 10239999⟩⟩ claim5Chunk225Tree = true := by decide +kernel

theorem claim5Chunk225 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10679, 1279999⟩, ⟨85433, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk225_ok

private def claim5Chunk226Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170867, 20479999⟩
      (.scale ⟨341733, 40959999⟩
        (.scale ⟨136693, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683467, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68347, 8191999⟩
        (.scale ⟨683469, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683471, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk226_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85433, 10239999⟩, ⟨42717, 5119999⟩⟩ claim5Chunk226Tree = true := by decide +kernel

theorem claim5Chunk226 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85433, 10239999⟩, ⟨42717, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk226_ok

private def claim5Chunk227Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170869, 20479999⟩
      (.scale ⟨341737, 40959999⟩
        (.scale ⟨683473, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨27339, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341739, 40959999⟩
        (.scale ⟨683477, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683479, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk227_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42717, 5119999⟩, ⟨17087, 2047999⟩⟩ claim5Chunk227Tree = true := by decide +kernel

theorem claim5Chunk227 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42717, 5119999⟩, ⟨17087, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk227_ok

end Erdos361.Certificates.Row23Windows
