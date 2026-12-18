module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk252Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨4277, 511999⟩
      (.scale ⟨42769, 5119999⟩
        (.scale ⟨85537, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85539, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42771, 5119999⟩
        (.scale ⟨85541, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85543, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk252_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2673, 319999⟩, ⟨10693, 1279999⟩⟩ claim5Chunk252Tree = true := by decide +kernel

theorem claim5Chunk252 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2673, 319999⟩, ⟨10693, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk252_ok

private def claim5Chunk253Tree : Tree :=
  (.scale ⟨17109, 2047999⟩
    (.cutoff ⟨14123, 33599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.leaf ⟨41, .unshifted, false, false⟩))
    (.cutoff ⟨14123, 33599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨171091, 20479999⟩
        (.scale ⟨342181, 40959999⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.scale ⟨684363, 81919999⟩
            (.cutoff ⟨9419, 22399⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨9419, 22399⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨342183, 40959999⟩
          (.scale ⟨136873, 16383999⟩
            (.cutoff ⟨9419, 22399⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨9419, 22399⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨684367, 81919999⟩
            (.cutoff ⟨9419, 22399⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨9419, 22399⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk253_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10693, 1279999⟩, ⟨42773, 5119999⟩⟩ claim5Chunk253Tree = true := by decide +kernel

theorem claim5Chunk253 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10693, 1279999⟩, ⟨42773, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk253_ok

private def claim5Chunk254Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171093, 20479999⟩
      (.scale ⟨68437, 8191999⟩
        (.scale ⟨684369, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684371, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342187, 40959999⟩
        (.scale ⟨684373, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨1095, 131071⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk254_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42773, 5119999⟩, ⟨85547, 10239999⟩⟩ claim5Chunk254Tree = true := by decide +kernel

theorem claim5Chunk254 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42773, 5119999⟩, ⟨85547, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk254_ok

private def claim5Chunk255Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨34219, 4095999⟩
      (.scale ⟨342189, 40959999⟩
        (.scale ⟨684377, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684379, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342191, 40959999⟩
        (.scale ⟨684381, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684383, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk255_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85547, 10239999⟩, ⟨21387, 2559999⟩⟩ claim5Chunk255Tree = true := by decide +kernel

theorem claim5Chunk255 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85547, 10239999⟩, ⟨21387, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk255_ok

private def claim5Chunk256Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171097, 20479999⟩
      (.scale ⟨342193, 40959999⟩
        (.scale ⟨136877, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684387, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68439, 8191999⟩
        (.scale ⟨684389, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684391, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk256_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21387, 2559999⟩, ⟨85549, 10239999⟩⟩ claim5Chunk256Tree = true := by decide +kernel

theorem claim5Chunk256 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21387, 2559999⟩, ⟨85549, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk256_ok

private def claim5Chunk257Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171099, 20479999⟩
      (.scale ⟨342197, 40959999⟩
        (.scale ⟨684393, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136879, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342199, 40959999⟩
        (.scale ⟨684397, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684399, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk257_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85549, 10239999⟩, ⟨1711, 204799⟩⟩ claim5Chunk257Tree = true := by decide +kernel

theorem claim5Chunk257 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85549, 10239999⟩, ⟨1711, 204799⟩⟩ .five :=
  tree_sound claim5Chunk257_ok

end Erdos361.Certificates.Row23Windows
