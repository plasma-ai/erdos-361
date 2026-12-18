module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk090Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk090_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 1599⟩, ⟨651, 79999⟩⟩ claim5Chunk090Tree = true := by decide +kernel

theorem claim5Chunk090 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 1599⟩, ⟨651, 79999⟩⟩ .five :=
  tree_sound claim5Chunk090_ok

private def claim5Chunk091Tree : Tree :=
  (.scale ⟨521, 63999⟩
    (.leaf ⟨42, .unshifted, false, false⟩)
    (.scale ⟨5211, 639999⟩
      (.leaf ⟨42, .unshifted, false, false⟩)
      (.scale ⟨10423, 1279999⟩
        (.cutoff ⟨7067, 16799⟩
          (.scale ⟨4169, 511999⟩
            (.scale ⟨41689, 5119999⟩
              (.leaf ⟨42, .unshifted, false, false⟩)
              (.scale ⟨83379, 10239999⟩
                (.leaf ⟨42, .unshifted, false, false⟩)
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))))
            (.scale ⟨41691, 5119999⟩
              (.scale ⟨83381, 10239999⟩
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩)))
              (.scale ⟨83383, 10239999⟩
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩)))))
          (.leaf ⟨42, .unshifted, false, false⟩))
        (.cutoff ⟨7067, 16799⟩
          (.scale ⟨20847, 2559999⟩
            (.scale ⟨41693, 5119999⟩
              (.scale ⟨16677, 2047999⟩
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩)))
              (.scale ⟨83387, 10239999⟩
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))))
            (.scale ⟨8339, 1023999⟩
              (.scale ⟨83389, 10239999⟩
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩)))
              (.scale ⟨83391, 10239999⟩
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩))
                (.cutoff ⟨14123, 33599⟩
                  (.leaf ⟨41, .length, false, false⟩)
                  (.leaf ⟨42, .unshifted, false, false⟩)))))
          (.leaf ⟨42, .unshifted, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk091_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨651, 79999⟩, ⟨1303, 159999⟩⟩ claim5Chunk091Tree = true := by decide +kernel

theorem claim5Chunk091 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨651, 79999⟩, ⟨1303, 159999⟩⟩ .five :=
  tree_sound claim5Chunk091_ok

private def claim5Chunk092Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk092_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨651, 79999⟩, ⟨1303, 159999⟩⟩ claim5Chunk092Tree = true := by decide +kernel

theorem claim5Chunk092 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨651, 79999⟩, ⟨1303, 159999⟩⟩ .five :=
  tree_sound claim5Chunk092_ok

private def claim5Chunk093Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20849, 2559999⟩
      (.scale ⟨41697, 5119999⟩
        (.scale ⟨83393, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16679, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41699, 5119999⟩
        (.scale ⟨83397, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83399, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk093_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1303, 159999⟩, ⟨417, 51199⟩⟩ claim5Chunk093Tree = true := by decide +kernel

theorem claim5Chunk093 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1303, 159999⟩, ⟨417, 51199⟩⟩ .five :=
  tree_sound claim5Chunk093_ok

private def claim5Chunk094Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20851, 2559999⟩
      (.scale ⟨41701, 5119999⟩
        (.scale ⟨83401, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83403, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41703, 5119999⟩
        (.scale ⟨16681, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83407, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk094_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨417, 51199⟩, ⟨5213, 639999⟩⟩ claim5Chunk094Tree = true := by decide +kernel

theorem claim5Chunk094 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨417, 51199⟩, ⟨5213, 639999⟩⟩ .five :=
  tree_sound claim5Chunk094_ok

private def claim5Chunk095Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20853, 2559999⟩
      (.scale ⟨8341, 1023999⟩
        (.scale ⟨83409, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83411, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41707, 5119999⟩
        (.scale ⟨83413, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16683, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk095_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5213, 639999⟩, ⟨10427, 1279999⟩⟩ claim5Chunk095Tree = true := by decide +kernel

theorem claim5Chunk095 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5213, 639999⟩, ⟨10427, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk095_ok

end Erdos361.Certificates.Row23Windows
