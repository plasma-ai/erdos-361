module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk078Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨20457, 2559999⟩
      (.scale ⟨40913, 5119999⟩
        (.scale ⟨3273, 409599⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81827, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨8183, 1023999⟩
        (.scale ⟨81829, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81831, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk078_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2557, 319999⟩, ⟨10229, 1279999⟩⟩ claim5Chunk078Tree = true := by decide +kernel

theorem claim5Chunk078 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2557, 319999⟩, ⟨10229, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk078_ok

private def claim5Chunk079Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.scale ⟨20459, 2559999⟩
      (.scale ⟨40917, 5119999⟩
        (.scale ⟨81833, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨16367, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨40919, 5119999⟩
        (.scale ⟨81837, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81839, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk079_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10229, 1279999⟩, ⟨1023, 127999⟩⟩ claim5Chunk079Tree = true := by decide +kernel

theorem claim5Chunk079 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10229, 1279999⟩, ⟨1023, 127999⟩⟩ .five :=
  tree_sound claim5Chunk079_ok

private def claim5Chunk080Tree : Tree :=
  (.scale ⟨10231, 1279999⟩
    (.cutoff ⟨7067, 16799⟩
      (.leaf ⟨42, .length, false, false⟩)
      (.scale ⟨20461, 2559999⟩
        (.scale ⟨40921, 5119999⟩
          (.scale ⟨81841, 10239999⟩
            (.cutoff ⟨943, 2239⟩
              (.leaf ⟨42, .length, false, false⟩)
              (.leaf ⟨43, .unshifted, false, false⟩))
            (.leaf ⟨42, .length, false, false⟩))
          (.leaf ⟨42, .length, false, false⟩))
        (.leaf ⟨42, .length, false, false⟩)))
    (.leaf ⟨42, .length, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk080_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1023, 127999⟩, ⟨1279, 159999⟩⟩ claim5Chunk080Tree = true := by decide +kernel

theorem claim5Chunk080 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1023, 127999⟩, ⟨1279, 159999⟩⟩ .five :=
  tree_sound claim5Chunk080_ok

private def claim5Chunk081Tree : Tree :=
  (.leaf ⟨43, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk081_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨639, 79999⟩, ⟨1279, 159999⟩⟩ claim5Chunk081Tree = true := by decide +kernel

theorem claim5Chunk081 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨639, 79999⟩, ⟨1279, 159999⟩⟩ .five :=
  tree_sound claim5Chunk081_ok

private def claim5Chunk082Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨42, .length, false, false⟩)
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk082_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1279, 159999⟩, ⟨1, 124⟩⟩ claim5Chunk082Tree = true := by decide +kernel

theorem claim5Chunk082 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1279, 159999⟩, ⟨1, 124⟩⟩ .five :=
  tree_sound claim5Chunk082_ok

private def claim5Chunk083Tree : Tree :=
  (.scale ⟨641, 79999⟩
    (.scale ⟨1281, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩)))
    (.scale ⟨1283, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.scale ⟨2567, 319999⟩
          (.leaf ⟨43, .unshifted, false, false⟩)
          (.scale ⟨1027, 127999⟩
            (.leaf ⟨43, .unshifted, false, false⟩)
            (.scale ⟨10271, 1279999⟩
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk083_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 124⟩, ⟨321, 39999⟩⟩ claim5Chunk083Tree = true := by decide +kernel

theorem claim5Chunk083 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 124⟩, ⟨321, 39999⟩⟩ .five :=
  tree_sound claim5Chunk083_ok

end Erdos361.Certificates.Row23Windows
