module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk306Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk306_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5349, 639999⟩, ⟨10699, 1279999⟩⟩ claim5Chunk306Tree = true := by decide +kernel

theorem claim5Chunk306 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5349, 639999⟩, ⟨10699, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk306_ok

private def claim5Chunk307Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨34237, 4095999⟩
      (.scale ⟨342369, 40959999⟩
        (.scale ⟨684737, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684739, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342371, 40959999⟩
        (.scale ⟨684741, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684743, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk307_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10699, 1279999⟩, ⟨85593, 10239999⟩⟩ claim5Chunk307Tree = true := by decide +kernel

theorem claim5Chunk307 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10699, 1279999⟩, ⟨85593, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk307_ok

private def claim5Chunk308Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171187, 20479999⟩
      (.scale ⟨342373, 40959999⟩
        (.scale ⟨136949, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684747, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨2739, 327679⟩
        (.scale ⟨684749, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684751, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk308_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85593, 10239999⟩, ⟨42797, 5119999⟩⟩ claim5Chunk308Tree = true := by decide +kernel

theorem claim5Chunk308 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85593, 10239999⟩, ⟨42797, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk308_ok

private def claim5Chunk309Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171189, 20479999⟩
      (.scale ⟨342377, 40959999⟩
        (.scale ⟨684753, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136951, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342379, 40959999⟩
        (.scale ⟨684757, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684759, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk309_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42797, 5119999⟩, ⟨17119, 2047999⟩⟩ claim5Chunk309Tree = true := by decide +kernel

theorem claim5Chunk309 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42797, 5119999⟩, ⟨17119, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk309_ok

private def claim5Chunk310Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171191, 20479999⟩
      (.scale ⟨342381, 40959999⟩
        (.scale ⟨684761, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684763, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342383, 40959999⟩
        (.scale ⟨136953, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684767, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk310_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17119, 2047999⟩, ⟨21399, 2559999⟩⟩ claim5Chunk310Tree = true := by decide +kernel

theorem claim5Chunk310 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17119, 2047999⟩, ⟨21399, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk310_ok

private def claim5Chunk311Tree : Tree :=
  (.scale ⟨42799, 5119999⟩
    (.scale ⟨85597, 10239999⟩
      (.cutoff ⟨14123, 33599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.scale ⟨171193, 20479999⟩
          (.scale ⟨68477, 8191999⟩
            (.scale ⟨684769, 81919999⟩
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩)))
            (.scale ⟨684771, 81919999⟩
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))))
          (.scale ⟨342387, 40959999⟩
            (.scale ⟨684773, 81919999⟩
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩)))
            (.scale ⟨27391, 3276799⟩
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))))))
      (.cutoff ⟨14123, 33599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.scale ⟨34239, 4095999⟩
          (.scale ⟨342389, 40959999⟩
            (.scale ⟨684777, 81919999⟩
              (.cutoff ⟨9419, 22399⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.leaf ⟨40, .length, false, false⟩))
            (.leaf ⟨40, .length, false, false⟩))
          (.leaf ⟨40, .length, false, false⟩))))
    (.leaf ⟨40, .length, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk311_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21399, 2559999⟩, ⟨107, 12799⟩⟩ claim5Chunk311Tree = true := by decide +kernel

theorem claim5Chunk311 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21399, 2559999⟩, ⟨107, 12799⟩⟩ .five :=
  tree_sound claim5Chunk311_ok

end Erdos361.Certificates.Row23Windows
