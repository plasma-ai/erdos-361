module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk186Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170797, 20479999⟩
      (.scale ⟨341593, 40959999⟩
        (.scale ⟨136637, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683187, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68319, 8191999⟩
        (.scale ⟨683189, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683191, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk186_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42699, 5119999⟩, ⟨85399, 10239999⟩⟩ claim5Chunk186Tree = true := by decide +kernel

theorem claim5Chunk186 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42699, 5119999⟩, ⟨85399, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk186_ok

private def claim5Chunk187Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170799, 20479999⟩
      (.scale ⟨341597, 40959999⟩
        (.scale ⟨683193, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136639, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341599, 40959999⟩
        (.scale ⟨683197, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683199, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk187_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85399, 10239999⟩, ⟨427, 51199⟩⟩ claim5Chunk187Tree = true := by decide +kernel

theorem claim5Chunk187 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85399, 10239999⟩, ⟨427, 51199⟩⟩ .five :=
  tree_sound claim5Chunk187_ok

private def claim5Chunk188Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk188_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5337, 639999⟩, ⟨427, 51199⟩⟩ claim5Chunk188Tree = true := by decide +kernel

theorem claim5Chunk188 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5337, 639999⟩, ⟨427, 51199⟩⟩ .five :=
  tree_sound claim5Chunk188_ok

private def claim5Chunk189Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170801, 20479999⟩
      (.scale ⟨341601, 40959999⟩
        (.scale ⟨683201, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683203, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341603, 40959999⟩
        (.scale ⟨136641, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683207, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk189_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨427, 51199⟩, ⟨85401, 10239999⟩⟩ claim5Chunk189Tree = true := by decide +kernel

theorem claim5Chunk189 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨427, 51199⟩, ⟨85401, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk189_ok

private def claim5Chunk190Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170803, 20479999⟩
      (.scale ⟨68321, 8191999⟩
        (.scale ⟨683209, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683211, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341607, 40959999⟩
        (.scale ⟨683213, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136643, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk190_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85401, 10239999⟩, ⟨42701, 5119999⟩⟩ claim5Chunk190Tree = true := by decide +kernel

theorem claim5Chunk190 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85401, 10239999⟩, ⟨42701, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk190_ok

private def claim5Chunk191Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34161, 4095999⟩
      (.scale ⟨341609, 40959999⟩
        (.scale ⟨683217, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683219, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341611, 40959999⟩
        (.scale ⟨683221, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683223, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk191_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42701, 5119999⟩, ⟨85403, 10239999⟩⟩ claim5Chunk191Tree = true := by decide +kernel

theorem claim5Chunk191 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42701, 5119999⟩, ⟨85403, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk191_ok

end Erdos361.Certificates.Row23Windows
