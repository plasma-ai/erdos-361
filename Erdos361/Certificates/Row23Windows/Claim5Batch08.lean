module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk048Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨44, .length, false, false⟩)
    (.scale ⟨2459, 319999⟩
      (.scale ⟨4917, 639999⟩
        (.scale ⟨9833, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨1967, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))))
      (.scale ⟨4919, 639999⟩
        (.scale ⟨9837, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨9839, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.leaf ⟨44, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk048_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1229, 159999⟩, ⟨123, 15999⟩⟩ claim5Chunk048Tree = true := by decide +kernel

theorem claim5Chunk048 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1229, 159999⟩, ⟨123, 15999⟩⟩ .five :=
  tree_sound claim5Chunk048_ok

private def claim5Chunk049Tree : Tree :=
  (.leaf ⟨44, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk049_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨123, 15999⟩, ⟨77, 9999⟩⟩ claim5Chunk049Tree = true := by decide +kernel

theorem claim5Chunk049 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨123, 15999⟩, ⟨77, 9999⟩⟩ .five :=
  tree_sound claim5Chunk049_ok

private def claim5Chunk050Tree : Tree :=
  (.scale ⟨309, 39999⟩
    (.leaf ⟨44, .length, false, false⟩)
    (.scale ⟨619, 79999⟩
      (.scale ⟨1237, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨44, .unshifted, false, false⟩)
          (.leaf ⟨44, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨44, .unshifted, false, false⟩)
          (.leaf ⟨44, .length, false, false⟩)))
      (.scale ⟨1239, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨44, .unshifted, false, false⟩)
          (.leaf ⟨44, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨44, .unshifted, false, false⟩)
          (.leaf ⟨44, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk050_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨77, 9999⟩, ⟨31, 3999⟩⟩ claim5Chunk050Tree = true := by decide +kernel

theorem claim5Chunk050 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨77, 9999⟩, ⟨31, 3999⟩⟩ .five :=
  tree_sound claim5Chunk050_ok

private def claim5Chunk051Tree : Tree :=
  (.scale ⟨621, 79999⟩
    (.scale ⟨1241, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .unshifted, false, false⟩)
        (.leaf ⟨44, .length, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .unshifted, false, false⟩)
        (.leaf ⟨44, .length, false, false⟩)))
    (.leaf ⟨44, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk051_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨311, 39999⟩⟩ claim5Chunk051Tree = true := by decide +kernel

theorem claim5Chunk051 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨31, 3999⟩, ⟨311, 39999⟩⟩ .five :=
  tree_sound claim5Chunk051_ok

private def claim5Chunk052Tree : Tree :=
  (.scale ⟨249, 31999⟩
    (.cutoff ⟨3539, 8399⟩
      (.scale ⟨2489, 319999⟩
        (.leaf ⟨44, .unshifted, false, false⟩)
        (.scale ⟨4979, 639999⟩
          (.leaf ⟨44, .unshifted, false, false⟩)
          (.scale ⟨9959, 1279999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩)))))
      (.leaf ⟨44, .unshifted, false, false⟩))
    (.cutoff ⟨3539, 8399⟩
      (.scale ⟨2491, 319999⟩
        (.scale ⟨4981, 639999⟩
          (.scale ⟨9961, 1279999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩)))
          (.scale ⟨9963, 1279999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))))
        (.scale ⟨4983, 639999⟩
          (.scale ⟨1993, 255999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩)))
          (.scale ⟨9967, 1279999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩)))))
      (.leaf ⟨44, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk052_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨311, 39999⟩, ⟨623, 79999⟩⟩ claim5Chunk052Tree = true := by decide +kernel

theorem claim5Chunk052 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨311, 39999⟩, ⟨623, 79999⟩⟩ .five :=
  tree_sound claim5Chunk052_ok

private def claim5Chunk053Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2493, 319999⟩
      (.scale ⟨997, 127999⟩
        (.scale ⟨9969, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨9971, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))))
      (.scale ⟨4987, 639999⟩
        (.scale ⟨9973, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨399, 51199⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))))
    (.leaf ⟨44, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk053_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨623, 79999⟩, ⟨1247, 159999⟩⟩ claim5Chunk053Tree = true := by decide +kernel

theorem claim5Chunk053 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨623, 79999⟩, ⟨1247, 159999⟩⟩ .five :=
  tree_sound claim5Chunk053_ok

end Erdos361.Certificates.Row23Windows
