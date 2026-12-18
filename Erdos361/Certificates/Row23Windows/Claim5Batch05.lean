module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk030Tree : Tree :=
  (.scale ⟨281, 39999⟩
    (.scale ⟨561, 79999⟩
      (.scale ⟨1121, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩)))
      (.scale ⟨1123, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩))))
    (.scale ⟨563, 79999⟩
      (.scale ⟨9, 1279⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩)))
      (.scale ⟨1127, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.leaf ⟨49, .unshifted, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk030_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨7, 999⟩, ⟨141, 19999⟩⟩ claim5Chunk030Tree = true := by decide +kernel

theorem claim5Chunk030 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨7, 999⟩, ⟨141, 19999⟩⟩ .five :=
  tree_sound claim5Chunk030_ok

private def claim5Chunk031Tree : Tree :=
  (.scale ⟨71, 9999⟩
    (.scale ⟨283, 39999⟩
      (.leaf ⟨48, .length, false, false⟩)
      (.scale ⟨567, 79999⟩
        (.leaf ⟨48, .length, false, false⟩)
        (.scale ⟨227, 31999⟩
          (.leaf ⟨48, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨48, .unshifted, false, false⟩)
            (.leaf ⟨48, .length, false, false⟩)))))
    (.scale ⟨57, 7999⟩
      (.scale ⟨569, 79999⟩
        (.scale ⟨1137, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨48, .unshifted, false, false⟩)
            (.leaf ⟨48, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨48, .unshifted, false, false⟩)
            (.leaf ⟨48, .length, false, false⟩)))
        (.scale ⟨1139, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨48, .unshifted, false, false⟩)
            (.leaf ⟨48, .length, false, false⟩))
          (.leaf ⟨48, .unshifted, false, false⟩)))
      (.scale ⟨571, 79999⟩
        (.leaf ⟨48, .unshifted, false, false⟩)
        (.scale ⟨1143, 159999⟩
          (.leaf ⟨48, .unshifted, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.scale ⟨2287, 319999⟩
              (.scale ⟨4573, 639999⟩
                (.scale ⟨1829, 255999⟩
                  (.cutoff ⟨7067, 16799⟩
                    (.leaf ⟨47, .length, false, false⟩)
                    (.leaf ⟨48, .unshifted, false, false⟩))
                  (.cutoff ⟨7067, 16799⟩
                    (.leaf ⟨47, .length, false, false⟩)
                    (.leaf ⟨48, .unshifted, false, false⟩)))
                (.scale ⟨9147, 1279999⟩
                  (.cutoff ⟨7067, 16799⟩
                    (.leaf ⟨47, .length, false, false⟩)
                    (.leaf ⟨48, .unshifted, false, false⟩))
                  (.cutoff ⟨7067, 16799⟩
                    (.leaf ⟨47, .length, false, false⟩)
                    (.leaf ⟨48, .unshifted, false, false⟩))))
              (.leaf ⟨47, .length, false, false⟩))
            (.leaf ⟨48, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk031_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨141, 19999⟩, ⟨143, 19999⟩⟩ claim5Chunk031Tree = true := by decide +kernel

theorem claim5Chunk031 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨141, 19999⟩, ⟨143, 19999⟩⟩ .five :=
  tree_sound claim5Chunk031_ok

private def claim5Chunk032Tree : Tree :=
  (.scale ⟨9, 1249⟩
    (.scale ⟨287, 39999⟩
      (.scale ⟨573, 79999⟩
        (.scale ⟨229, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩)))
        (.scale ⟨1147, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩))))
      (.scale ⟨23, 3199⟩
        (.scale ⟨1149, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩)))
        (.scale ⟨1151, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .length, false, false⟩)
            (.leaf ⟨48, .unshifted, false, false⟩)))))
    (.scale ⟨289, 39999⟩
      (.leaf ⟨47, .length, false, false⟩)
      (.scale ⟨579, 79999⟩
        (.leaf ⟨47, .length, false, false⟩)
        (.scale ⟨1159, 159999⟩
          (.leaf ⟨47, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨47, .unshifted, false, false⟩)
            (.leaf ⟨47, .length, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk032_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨143, 19999⟩, ⟨29, 3999⟩⟩ claim5Chunk032Tree = true := by decide +kernel

theorem claim5Chunk032 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨143, 19999⟩, ⟨29, 3999⟩⟩ .five :=
  tree_sound claim5Chunk032_ok

private def claim5Chunk033Tree : Tree :=
  (.scale ⟨291, 39999⟩
    (.scale ⟨581, 79999⟩
      (.scale ⟨1161, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨47, .unshifted, false, false⟩)
          (.leaf ⟨47, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨47, .unshifted, false, false⟩)
          (.leaf ⟨47, .length, false, false⟩)))
      (.scale ⟨1163, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨47, .unshifted, false, false⟩)
          (.leaf ⟨47, .length, false, false⟩))
        (.leaf ⟨47, .unshifted, false, false⟩)))
    (.scale ⟨583, 79999⟩
      (.leaf ⟨47, .unshifted, false, false⟩)
      (.scale ⟨1167, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.scale ⟨2333, 319999⟩
            (.leaf ⟨47, .unshifted, false, false⟩)
            (.scale ⟨4667, 639999⟩
              (.leaf ⟨47, .unshifted, false, false⟩)
              (.scale ⟨1867, 255999⟩
                (.leaf ⟨47, .unshifted, false, false⟩)
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩)))))
          (.leaf ⟨47, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.scale ⟨467, 63999⟩
            (.scale ⟨4669, 639999⟩
              (.scale ⟨9337, 1279999⟩
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩))
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩)))
              (.scale ⟨9339, 1279999⟩
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩))
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩))))
            (.scale ⟨4671, 639999⟩
              (.scale ⟨9341, 1279999⟩
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩))
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩)))
              (.scale ⟨9343, 1279999⟩
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩))
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩)))))
          (.leaf ⟨47, .unshifted, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk033_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨29, 3999⟩, ⟨73, 9999⟩⟩ claim5Chunk033Tree = true := by decide +kernel

theorem claim5Chunk033 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨29, 3999⟩, ⟨73, 9999⟩⟩ .five :=
  tree_sound claim5Chunk033_ok

private def claim5Chunk034Tree : Tree :=
  (.scale ⟨293, 39999⟩
    (.scale ⟨117, 15999⟩
      (.scale ⟨1169, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.scale ⟨2337, 319999⟩
            (.scale ⟨4673, 639999⟩
              (.scale ⟨1869, 255999⟩
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩))
                (.cutoff ⟨7067, 16799⟩
                  (.leaf ⟨46, .length, false, false⟩)
                  (.leaf ⟨47, .unshifted, false, false⟩)))
              (.leaf ⟨46, .length, false, false⟩))
            (.leaf ⟨46, .length, false, false⟩))
          (.leaf ⟨47, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩)))
      (.scale ⟨1171, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩))))
    (.scale ⟨587, 79999⟩
      (.scale ⟨1173, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩)))
      (.scale ⟨47, 6399⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨46, .length, false, false⟩)
          (.leaf ⟨47, .unshifted, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk034_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨73, 9999⟩, ⟨147, 19999⟩⟩ claim5Chunk034Tree = true := by decide +kernel

theorem claim5Chunk034 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨73, 9999⟩, ⟨147, 19999⟩⟩ .five :=
  tree_sound claim5Chunk034_ok

private def claim5Chunk035Tree : Tree :=
  (.scale ⟨37, 4999⟩
    (.scale ⟨59, 7999⟩
      (.scale ⟨589, 79999⟩
        (.scale ⟨1177, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨46, .length, false, false⟩)
            (.scale ⟨2353, 319999⟩
              (.leaf ⟨47, .unshifted, false, false⟩)
              (.scale ⟨4707, 639999⟩
                (.scale ⟨9413, 1279999⟩
                  (.leaf ⟨47, .unshifted, false, false⟩)
                  (.leaf ⟨46, .length, false, false⟩))
                (.leaf ⟨46, .length, false, false⟩))))
          (.leaf ⟨46, .length, false, false⟩))
        (.leaf ⟨46, .length, false, false⟩))
      (.leaf ⟨46, .length, false, false⟩))
    (.scale ⟨297, 39999⟩
      (.scale ⟨593, 79999⟩
        (.scale ⟨237, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨46, .unshifted, false, false⟩)
            (.leaf ⟨46, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨46, .unshifted, false, false⟩)
            (.leaf ⟨46, .length, false, false⟩)))
        (.scale ⟨1187, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨46, .unshifted, false, false⟩)
            (.leaf ⟨46, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨46, .unshifted, false, false⟩)
            (.leaf ⟨46, .length, false, false⟩))))
      (.scale ⟨119, 15999⟩
        (.leaf ⟨46, .unshifted, false, false⟩)
        (.scale ⟨1191, 159999⟩
          (.leaf ⟨46, .unshifted, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.scale ⟨2383, 319999⟩
              (.leaf ⟨46, .unshifted, false, false⟩)
              (.scale ⟨4767, 639999⟩
                (.leaf ⟨46, .unshifted, false, false⟩)
                (.scale ⟨1907, 255999⟩
                  (.cutoff ⟨7067, 16799⟩
                    (.leaf ⟨45, .length, false, false⟩)
                    (.leaf ⟨46, .unshifted, false, false⟩))
                  (.cutoff ⟨7067, 16799⟩
                    (.leaf ⟨45, .length, false, false⟩)
                    (.leaf ⟨46, .unshifted, false, false⟩)))))
            (.leaf ⟨46, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk035_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨147, 19999⟩, ⟨149, 19999⟩⟩ claim5Chunk035Tree = true := by decide +kernel

theorem claim5Chunk035 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨147, 19999⟩, ⟨149, 19999⟩⟩ .five :=
  tree_sound claim5Chunk035_ok

end Erdos361.Certificates.Row23Windows
