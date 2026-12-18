module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk072Tree : Tree :=
  (.scale ⟨5099, 639999⟩
    (.scale ⟨10197, 1279999⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩)))
    (.scale ⟨10199, 1279999⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk072_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2549, 319999⟩, ⟨51, 6399⟩⟩ claim5Chunk072Tree = true := by decide +kernel

theorem claim5Chunk072 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2549, 319999⟩, ⟨51, 6399⟩⟩ .five :=
  tree_sound claim5Chunk072_ok

private def claim5Chunk073Tree : Tree :=
  (.leaf ⟨43, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk073_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨637, 79999⟩, ⟨51, 6399⟩⟩ claim5Chunk073Tree = true := by decide +kernel

theorem claim5Chunk073 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨637, 79999⟩, ⟨51, 6399⟩⟩ .five :=
  tree_sound claim5Chunk073_ok

private def claim5Chunk074Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2551, 319999⟩
      (.scale ⟨5101, 639999⟩
        (.scale ⟨10201, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10203, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5103, 639999⟩
        (.scale ⟨2041, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10207, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk074_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨51, 6399⟩, ⟨319, 39999⟩⟩ claim5Chunk074Tree = true := by decide +kernel

theorem claim5Chunk074 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨51, 6399⟩, ⟨319, 39999⟩⟩ .five :=
  tree_sound claim5Chunk074_ok

private def claim5Chunk075Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2553, 319999⟩
      (.scale ⟨1021, 127999⟩
        (.scale ⟨10209, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10211, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5107, 639999⟩
        (.scale ⟨10213, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨2043, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk075_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨319, 39999⟩, ⟨1277, 159999⟩⟩ claim5Chunk075Tree = true := by decide +kernel

theorem claim5Chunk075 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨319, 39999⟩, ⟨1277, 159999⟩⟩ .five :=
  tree_sound claim5Chunk075_ok

private def claim5Chunk076Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨511, 63999⟩
      (.scale ⟨5109, 639999⟩
        (.scale ⟨10217, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10219, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨5111, 639999⟩
        (.scale ⟨10221, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨10223, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk076_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1277, 159999⟩, ⟨639, 79999⟩⟩ claim5Chunk076Tree = true := by decide +kernel

theorem claim5Chunk076 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1277, 159999⟩, ⟨639, 79999⟩⟩ .five :=
  tree_sound claim5Chunk076_ok

private def claim5Chunk077Tree : Tree :=
  (.scale ⟨5113, 639999⟩
    (.scale ⟨409, 51199⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩)))
    (.scale ⟨10227, 1279999⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.scale ⟨4091, 511999⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.scale ⟨40911, 5119999⟩
            (.leaf ⟨43, .unshifted, false, false⟩)
            (.scale ⟨81823, 10239999⟩
              (.cutoff ⟨943, 2239⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨943, 2239⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk077_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨639, 79999⟩, ⟨2557, 319999⟩⟩ claim5Chunk077Tree = true := by decide +kernel

theorem claim5Chunk077 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨639, 79999⟩, ⟨2557, 319999⟩⟩ .five :=
  tree_sound claim5Chunk077_ok

end Erdos361.Certificates.Row23Windows
