module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk336Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171477, 20479999⟩
      (.scale ⟨342953, 40959999⟩
        (.scale ⟨137181, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685907, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68591, 8191999⟩
        (.scale ⟨685909, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685911, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk336_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42869, 5119999⟩, ⟨85739, 10239999⟩⟩ claim5Chunk336Tree = true := by decide +kernel

theorem claim5Chunk336 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42869, 5119999⟩, ⟨85739, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk336_ok

private def claim5Chunk337Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171479, 20479999⟩
      (.scale ⟨342957, 40959999⟩
        (.scale ⟨685913, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137183, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342959, 40959999⟩
        (.scale ⟨685917, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685919, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk337_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85739, 10239999⟩, ⟨4287, 511999⟩⟩ claim5Chunk337Tree = true := by decide +kernel

theorem claim5Chunk337 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85739, 10239999⟩, ⟨4287, 511999⟩⟩ .five :=
  tree_sound claim5Chunk337_ok

private def claim5Chunk338Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171481, 20479999⟩
      (.scale ⟨342961, 40959999⟩
        (.scale ⟨685921, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685923, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342963, 40959999⟩
        (.scale ⟨27437, 3276799⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685927, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk338_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨4287, 511999⟩, ⟨85741, 10239999⟩⟩ claim5Chunk338Tree = true := by decide +kernel

theorem claim5Chunk338 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨4287, 511999⟩, ⟨85741, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk338_ok

private def claim5Chunk339Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171483, 20479999⟩
      (.scale ⟨68593, 8191999⟩
        (.scale ⟨685929, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685931, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342967, 40959999⟩
        (.scale ⟨685933, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137187, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk339_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85741, 10239999⟩, ⟨42871, 5119999⟩⟩ claim5Chunk339Tree = true := by decide +kernel

theorem claim5Chunk339 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85741, 10239999⟩, ⟨42871, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk339_ok

private def claim5Chunk340Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨34297, 4095999⟩
      (.scale ⟨342969, 40959999⟩
        (.scale ⟨685937, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685939, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342971, 40959999⟩
        (.scale ⟨685941, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685943, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk340_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42871, 5119999⟩, ⟨85743, 10239999⟩⟩ claim5Chunk340Tree = true := by decide +kernel

theorem claim5Chunk340 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42871, 5119999⟩, ⟨85743, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk340_ok

private def claim5Chunk341Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171487, 20479999⟩
      (.scale ⟨342973, 40959999⟩
        (.scale ⟨137189, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685947, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨13719, 1638399⟩
        (.scale ⟨685949, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685951, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk341_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85743, 10239999⟩, ⟨5359, 639999⟩⟩ claim5Chunk341Tree = true := by decide +kernel

theorem claim5Chunk341 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85743, 10239999⟩, ⟨5359, 639999⟩⟩ .five :=
  tree_sound claim5Chunk341_ok

end Erdos361.Certificates.Row23Windows
