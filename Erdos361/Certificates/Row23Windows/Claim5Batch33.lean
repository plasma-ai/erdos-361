module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk198Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170817, 20479999⟩
      (.scale ⟨341633, 40959999⟩
        (.scale ⟨136653, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683267, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68327, 8191999⟩
        (.scale ⟨683269, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683271, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk198_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2669, 319999⟩, ⟨85409, 10239999⟩⟩ claim5Chunk198Tree = true := by decide +kernel

theorem claim5Chunk198 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2669, 319999⟩, ⟨85409, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk198_ok

private def claim5Chunk199Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170819, 20479999⟩
      (.scale ⟨341637, 40959999⟩
        (.scale ⟨683273, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨27331, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341639, 40959999⟩
        (.scale ⟨683277, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683279, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk199_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85409, 10239999⟩, ⟨8541, 1023999⟩⟩ claim5Chunk199Tree = true := by decide +kernel

theorem claim5Chunk199 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85409, 10239999⟩, ⟨8541, 1023999⟩⟩ .five :=
  tree_sound claim5Chunk199_ok

private def claim5Chunk200Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170821, 20479999⟩
      (.scale ⟨341641, 40959999⟩
        (.scale ⟨683281, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683283, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341643, 40959999⟩
        (.scale ⟨136657, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683287, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk200_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8541, 1023999⟩, ⟨85411, 10239999⟩⟩ claim5Chunk200Tree = true := by decide +kernel

theorem claim5Chunk200 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8541, 1023999⟩, ⟨85411, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk200_ok

private def claim5Chunk201Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170823, 20479999⟩
      (.scale ⟨68329, 8191999⟩
        (.scale ⟨683289, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683291, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341647, 40959999⟩
        (.scale ⟨683293, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136659, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk201_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85411, 10239999⟩, ⟨21353, 2559999⟩⟩ claim5Chunk201Tree = true := by decide +kernel

theorem claim5Chunk201 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85411, 10239999⟩, ⟨21353, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk201_ok

private def claim5Chunk202Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨6833, 819199⟩
      (.scale ⟨341649, 40959999⟩
        (.scale ⟨683297, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683299, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341651, 40959999⟩
        (.scale ⟨683301, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683303, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk202_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21353, 2559999⟩, ⟨85413, 10239999⟩⟩ claim5Chunk202Tree = true := by decide +kernel

theorem claim5Chunk202 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21353, 2559999⟩, ⟨85413, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk202_ok

private def claim5Chunk203Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170827, 20479999⟩
      (.scale ⟨341653, 40959999⟩
        (.scale ⟨136661, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683307, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68331, 8191999⟩
        (.scale ⟨683309, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683311, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk203_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85413, 10239999⟩, ⟨42707, 5119999⟩⟩ claim5Chunk203Tree = true := by decide +kernel

theorem claim5Chunk203 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85413, 10239999⟩, ⟨42707, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk203_ok

end Erdos361.Certificates.Row23Windows
