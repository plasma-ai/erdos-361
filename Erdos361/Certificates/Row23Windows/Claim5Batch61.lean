module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk366Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21467, 2559999⟩
      (.scale ⟨42933, 5119999⟩
        (.scale ⟨17173, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85867, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8587, 1023999⟩
        (.scale ⟨85869, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85871, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk366_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10733, 1279999⟩, ⟨5367, 639999⟩⟩ claim5Chunk366Tree = true := by decide +kernel

theorem claim5Chunk366 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10733, 1279999⟩, ⟨5367, 639999⟩⟩ .five :=
  tree_sound claim5Chunk366_ok

private def claim5Chunk367Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21469, 2559999⟩
      (.scale ⟨42937, 5119999⟩
        (.scale ⟨85873, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687, 81919⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42939, 5119999⟩
        (.scale ⟨85877, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85879, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk367_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5367, 639999⟩, ⟨2147, 255999⟩⟩ claim5Chunk367Tree = true := by decide +kernel

theorem claim5Chunk367 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5367, 639999⟩, ⟨2147, 255999⟩⟩ .five :=
  tree_sound claim5Chunk367_ok

private def claim5Chunk368Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21471, 2559999⟩
      (.scale ⟨42941, 5119999⟩
        (.scale ⟨85881, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85883, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42943, 5119999⟩
        (.scale ⟨17177, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85887, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk368_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2147, 255999⟩, ⟨671, 79999⟩⟩ claim5Chunk368Tree = true := by decide +kernel

theorem claim5Chunk368 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2147, 255999⟩, ⟨671, 79999⟩⟩ .five :=
  tree_sound claim5Chunk368_ok

private def claim5Chunk369Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk369_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1341, 159999⟩, ⟨671, 79999⟩⟩ claim5Chunk369Tree = true := by decide +kernel

theorem claim5Chunk369 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1341, 159999⟩, ⟨671, 79999⟩⟩ .five :=
  tree_sound claim5Chunk369_ok

private def claim5Chunk370Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21473, 2559999⟩
      (.scale ⟨8589, 1023999⟩
        (.scale ⟨85889, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85891, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42947, 5119999⟩
        (.scale ⟨85893, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17179, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk370_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨671, 79999⟩, ⟨10737, 1279999⟩⟩ claim5Chunk370Tree = true := by decide +kernel

theorem claim5Chunk370 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨671, 79999⟩, ⟨10737, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk370_ok

private def claim5Chunk371Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk371_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10737, 1279999⟩, ⟨5369, 639999⟩⟩ claim5Chunk371Tree = true := by decide +kernel

theorem claim5Chunk371 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10737, 1279999⟩, ⟨5369, 639999⟩⟩ .five :=
  tree_sound claim5Chunk371_ok

end Erdos361.Certificates.Row23Windows
