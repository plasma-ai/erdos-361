module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk036Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨477, 63999⟩
      (.scale ⟨4769, 639999⟩
        (.scale ⟨9537, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩)))
        (.scale ⟨9539, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))))
      (.scale ⟨4771, 639999⟩
        (.scale ⟨9541, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩)))
        (.scale ⟨9543, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩)))))
    (.leaf ⟨46, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk036_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨149, 19999⟩, ⟨1193, 159999⟩⟩ claim5Chunk036Tree = true := by decide +kernel

theorem claim5Chunk036 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨149, 19999⟩, ⟨1193, 159999⟩⟩ .five :=
  tree_sound claim5Chunk036_ok

private def claim5Chunk037Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2387, 319999⟩
      (.scale ⟨4773, 639999⟩
        (.scale ⟨1909, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩)))
        (.scale ⟨9547, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))))
      (.scale ⟨191, 25599⟩
        (.scale ⟨9549, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩)))
        (.scale ⟨9551, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨45, .length, false, false⟩)
            (.leaf ⟨46, .unshifted, false, false⟩)))))
    (.leaf ⟨46, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk037_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1193, 159999⟩, ⟨597, 79999⟩⟩ claim5Chunk037Tree = true := by decide +kernel

theorem claim5Chunk037 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1193, 159999⟩, ⟨597, 79999⟩⟩ .five :=
  tree_sound claim5Chunk037_ok

private def claim5Chunk038Tree : Tree :=
  (.scale ⟨239, 31999⟩
    (.cutoff ⟨3539, 8399⟩
      (.scale ⟨2389, 319999⟩
        (.scale ⟨4777, 639999⟩
          (.scale ⟨9553, 1279999⟩
            (.cutoff ⟨7067, 16799⟩
              (.leaf ⟨45, .length, false, false⟩)
              (.leaf ⟨46, .unshifted, false, false⟩))
            (.leaf ⟨45, .length, false, false⟩))
          (.leaf ⟨45, .length, false, false⟩))
        (.leaf ⟨45, .length, false, false⟩))
      (.leaf ⟨46, .unshifted, false, false⟩))
    (.cutoff ⟨3539, 8399⟩
      (.leaf ⟨45, .length, false, false⟩)
      (.leaf ⟨46, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk038_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨597, 79999⟩, ⟨299, 39999⟩⟩ claim5Chunk038Tree = true := by decide +kernel

theorem claim5Chunk038 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨597, 79999⟩, ⟨299, 39999⟩⟩ .five :=
  tree_sound claim5Chunk038_ok

private def claim5Chunk039Tree : Tree :=
  (.scale ⟨599, 79999⟩
    (.scale ⟨1197, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨45, .length, false, false⟩)
        (.leaf ⟨46, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨45, .length, false, false⟩)
        (.leaf ⟨46, .unshifted, false, false⟩)))
    (.scale ⟨1199, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨45, .length, false, false⟩)
        (.leaf ⟨46, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨45, .length, false, false⟩)
        (.leaf ⟨46, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk039_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨299, 39999⟩, ⟨3, 399⟩⟩ claim5Chunk039Tree = true := by decide +kernel

theorem claim5Chunk039 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨299, 39999⟩, ⟨3, 399⟩⟩ .five :=
  tree_sound claim5Chunk039_ok

private def claim5Chunk040Tree : Tree :=
  (.scale ⟨301, 39999⟩
    (.scale ⟨601, 79999⟩
      (.scale ⟨1201, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .length, false, false⟩)
          (.leaf ⟨46, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .length, false, false⟩)
          (.scale ⟨2403, 319999⟩
            (.leaf ⟨46, .unshifted, false, false⟩)
            (.scale ⟨4807, 639999⟩
              (.leaf ⟨46, .unshifted, false, false⟩)
              (.scale ⟨1923, 255999⟩
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩))
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩)))))))
      (.scale ⟨1203, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .length, false, false⟩)
          (.scale ⟨481, 63999⟩
            (.scale ⟨4809, 639999⟩
              (.scale ⟨9617, 1279999⟩
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩))
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩)))
              (.scale ⟨9619, 1279999⟩
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩))
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩))))
            (.scale ⟨4811, 639999⟩
              (.scale ⟨9621, 1279999⟩
                (.cutoff ⟨2363, 5599⟩
                  (.leaf ⟨45, .length, false, false⟩)
                  (.leaf ⟨46, .unshifted, false, false⟩))
                (.leaf ⟨45, .length, false, false⟩))
              (.leaf ⟨45, .length, false, false⟩))))
        (.leaf ⟨45, .length, false, false⟩)))
    (.leaf ⟨45, .length, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk040_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 399⟩, ⟨151, 19999⟩⟩ claim5Chunk040Tree = true := by decide +kernel

theorem claim5Chunk040 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 399⟩, ⟨151, 19999⟩⟩ .five :=
  tree_sound claim5Chunk040_ok

private def claim5Chunk041Tree : Tree :=
  (.scale ⟨303, 39999⟩
    (.scale ⟨121, 15999⟩
      (.scale ⟨1209, 159999⟩
        (.leaf ⟨45, .length, false, false⟩)
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.leaf ⟨45, .length, false, false⟩)))
      (.scale ⟨1211, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.leaf ⟨45, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.leaf ⟨45, .length, false, false⟩))))
    (.scale ⟨607, 79999⟩
      (.scale ⟨1213, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.leaf ⟨45, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.leaf ⟨45, .length, false, false⟩)))
      (.scale ⟨243, 31999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨45, .unshifted, false, false⟩)
          (.leaf ⟨45, .length, false, false⟩))
        (.leaf ⟨45, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk041_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨151, 19999⟩, ⟨19, 2499⟩⟩ claim5Chunk041Tree = true := by decide +kernel

theorem claim5Chunk041 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨151, 19999⟩, ⟨19, 2499⟩⟩ .five :=
  tree_sound claim5Chunk041_ok

end Erdos361.Certificates.Row23Windows
