module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk210Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170839, 20479999⟩
      (.scale ⟨341677, 40959999⟩
        (.scale ⟨683353, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136671, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341679, 40959999⟩
        (.scale ⟨683357, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683359, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk210_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85419, 10239999⟩, ⟨4271, 511999⟩⟩ claim5Chunk210Tree = true := by decide +kernel

theorem claim5Chunk210 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85419, 10239999⟩, ⟨4271, 511999⟩⟩ .five :=
  tree_sound claim5Chunk210_ok

private def claim5Chunk211Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170841, 20479999⟩
      (.scale ⟨341681, 40959999⟩
        (.scale ⟨683361, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683363, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341683, 40959999⟩
        (.scale ⟨136673, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683367, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk211_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4271, 511999⟩, ⟨85421, 10239999⟩⟩ claim5Chunk211Tree = true := by decide +kernel

theorem claim5Chunk211 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4271, 511999⟩, ⟨85421, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk211_ok

private def claim5Chunk212Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170843, 20479999⟩
      (.scale ⟨68337, 8191999⟩
        (.scale ⟨683369, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683371, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341687, 40959999⟩
        (.scale ⟨683373, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨5467, 655359⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk212_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85421, 10239999⟩, ⟨42711, 5119999⟩⟩ claim5Chunk212Tree = true := by decide +kernel

theorem claim5Chunk212 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85421, 10239999⟩, ⟨42711, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk212_ok

private def claim5Chunk213Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34169, 4095999⟩
      (.scale ⟨341689, 40959999⟩
        (.scale ⟨683377, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683379, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341691, 40959999⟩
        (.scale ⟨683381, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683383, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk213_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42711, 5119999⟩, ⟨85423, 10239999⟩⟩ claim5Chunk213Tree = true := by decide +kernel

theorem claim5Chunk213 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42711, 5119999⟩, ⟨85423, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk213_ok

private def claim5Chunk214Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170847, 20479999⟩
      (.scale ⟨341693, 40959999⟩
        (.scale ⟨136677, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683387, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68339, 8191999⟩
        (.scale ⟨683389, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683391, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk214_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85423, 10239999⟩, ⟨5339, 639999⟩⟩ claim5Chunk214Tree = true := by decide +kernel

theorem claim5Chunk214 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85423, 10239999⟩, ⟨5339, 639999⟩⟩ .five :=
  tree_sound claim5Chunk214_ok

private def claim5Chunk215Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk215_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10677, 1279999⟩, ⟨5339, 639999⟩⟩ claim5Chunk215Tree = true := by decide +kernel

theorem claim5Chunk215 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10677, 1279999⟩, ⟨5339, 639999⟩⟩ .five :=
  tree_sound claim5Chunk215_ok

end Erdos361.Certificates.Row23Windows
