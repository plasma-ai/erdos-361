module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk042Tree : Tree :=
  (.scale ⟨1217, 159999⟩
    (.leaf ⟨45, .unshifted, false, false⟩)
    (.cutoff ⟨3539, 8399⟩
      (.scale ⟨487, 63999⟩
        (.leaf ⟨45, .unshifted, false, false⟩)
        (.scale ⟨4871, 639999⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.scale ⟨9743, 1279999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨44, .length, false, false⟩)
              (.leaf ⟨45, .unshifted, false, false⟩))
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨44, .length, false, false⟩)
              (.leaf ⟨45, .unshifted, false, false⟩)))))
      (.leaf ⟨45, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk042_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 2499⟩, ⟨609, 79999⟩⟩ claim5Chunk042Tree = true := by decide +kernel

theorem claim5Chunk042 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 2499⟩, ⟨609, 79999⟩⟩ .five :=
  tree_sound claim5Chunk042_ok

private def claim5Chunk043Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2437, 319999⟩
      (.scale ⟨4873, 639999⟩
        (.scale ⟨1949, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨9747, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))))
      (.scale ⟨39, 5119⟩
        (.scale ⟨9749, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨9751, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))))
    (.leaf ⟨45, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk043_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨609, 79999⟩, ⟨1219, 159999⟩⟩ claim5Chunk043Tree = true := by decide +kernel

theorem claim5Chunk043 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨609, 79999⟩, ⟨1219, 159999⟩⟩ .five :=
  tree_sound claim5Chunk043_ok

private def claim5Chunk044Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2439, 319999⟩
      (.scale ⟨4877, 639999⟩
        (.scale ⟨9753, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨1951, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))))
      (.scale ⟨4879, 639999⟩
        (.scale ⟨9757, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨9759, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))))
    (.leaf ⟨45, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk044_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1219, 159999⟩, ⟨61, 7999⟩⟩ claim5Chunk044Tree = true := by decide +kernel

theorem claim5Chunk044 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1219, 159999⟩, ⟨61, 7999⟩⟩ .five :=
  tree_sound claim5Chunk044_ok

private def claim5Chunk045Tree : Tree :=
  (.scale ⟨611, 79999⟩
    (.scale ⟨1221, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.scale ⟨2441, 319999⟩
          (.scale ⟨4881, 639999⟩
            (.scale ⟨9761, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩)))
            (.scale ⟨9763, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩))))
          (.scale ⟨4883, 639999⟩
            (.scale ⟨1953, 255999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩)))
            (.scale ⟨9767, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩)))))
        (.leaf ⟨45, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.leaf ⟨45, .unshifted, false, false⟩)))
    (.scale ⟨1223, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.leaf ⟨45, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.leaf ⟨45, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk045_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨61, 7999⟩, ⟨153, 19999⟩⟩ claim5Chunk045Tree = true := by decide +kernel

theorem claim5Chunk045 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨61, 7999⟩, ⟨153, 19999⟩⟩ .five :=
  tree_sound claim5Chunk045_ok

private def claim5Chunk046Tree : Tree :=
  (.scale ⟨613, 79999⟩
    (.scale ⟨49, 6399⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.leaf ⟨45, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.leaf ⟨45, .unshifted, false, false⟩)))
    (.scale ⟨1227, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.leaf ⟨45, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨44, .length, false, false⟩)
        (.scale ⟨491, 63999⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.scale ⟨4911, 639999⟩
            (.leaf ⟨45, .unshifted, false, false⟩)
            (.scale ⟨9823, 1279999⟩
              (.leaf ⟨45, .unshifted, false, false⟩)
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨44, .length, false, false⟩)
                (.leaf ⟨45, .unshifted, false, false⟩))))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk046_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨153, 19999⟩, ⟨307, 39999⟩⟩ claim5Chunk046Tree = true := by decide +kernel

theorem claim5Chunk046 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨153, 19999⟩, ⟨307, 39999⟩⟩ .five :=
  tree_sound claim5Chunk046_ok

private def claim5Chunk047Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨44, .length, false, false⟩)
    (.scale ⟨2457, 319999⟩
      (.scale ⟨4913, 639999⟩
        (.scale ⟨393, 51199⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨9827, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))))
      (.scale ⟨983, 127999⟩
        (.scale ⟨9829, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩)))
        (.scale ⟨9831, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨44, .length, false, false⟩)
            (.leaf ⟨45, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk047_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨307, 39999⟩, ⟨1229, 159999⟩⟩ claim5Chunk047Tree = true := by decide +kernel

theorem claim5Chunk047 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨307, 39999⟩, ⟨1229, 159999⟩⟩ .five :=
  tree_sound claim5Chunk047_ok

end Erdos361.Certificates.Row23Windows
