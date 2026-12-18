module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk342Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk342_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5359, 639999⟩, ⟨10719, 1279999⟩⟩ claim5Chunk342Tree = true := by decide +kernel

theorem claim5Chunk342 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5359, 639999⟩, ⟨10719, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk342_ok

private def claim5Chunk343Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171489, 20479999⟩
      (.scale ⟨342977, 40959999⟩
        (.scale ⟨685953, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137191, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342979, 40959999⟩
        (.scale ⟨685957, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685959, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk343_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨17149, 2047999⟩⟩ claim5Chunk343Tree = true := by decide +kernel

theorem claim5Chunk343 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5359, 639999⟩, ⟨17149, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk343_ok

private def claim5Chunk344Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171491, 20479999⟩
      (.scale ⟨342981, 40959999⟩
        (.scale ⟨685961, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685963, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342983, 40959999⟩
        (.scale ⟨137193, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685967, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk344_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨17149, 2047999⟩, ⟨42873, 5119999⟩⟩ claim5Chunk344Tree = true := by decide +kernel

theorem claim5Chunk344 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨17149, 2047999⟩, ⟨42873, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk344_ok

private def claim5Chunk345Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171493, 20479999⟩
      (.scale ⟨68597, 8191999⟩
        (.scale ⟨685969, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685971, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342987, 40959999⟩
        (.scale ⟨685973, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨27439, 3276799⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk345_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42873, 5119999⟩, ⟨85747, 10239999⟩⟩ claim5Chunk345Tree = true := by decide +kernel

theorem claim5Chunk345 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42873, 5119999⟩, ⟨85747, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk345_ok

private def claim5Chunk346Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨34299, 4095999⟩
      (.scale ⟨342989, 40959999⟩
        (.scale ⟨685977, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685979, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342991, 40959999⟩
        (.scale ⟨685981, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685983, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk346_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85747, 10239999⟩, ⟨21437, 2559999⟩⟩ claim5Chunk346Tree = true := by decide +kernel

theorem claim5Chunk346 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85747, 10239999⟩, ⟨21437, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk346_ok

private def claim5Chunk347Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171497, 20479999⟩
      (.scale ⟨342993, 40959999⟩
        (.scale ⟨137197, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685987, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68599, 8191999⟩
        (.scale ⟨685989, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685991, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk347_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21437, 2559999⟩, ⟨85749, 10239999⟩⟩ claim5Chunk347Tree = true := by decide +kernel

theorem claim5Chunk347 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21437, 2559999⟩, ⟨85749, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk347_ok

end Erdos361.Certificates.Row23Windows
