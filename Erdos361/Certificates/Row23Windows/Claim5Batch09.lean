module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk054Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨499, 63999⟩
      (.scale ⟨4989, 639999⟩
        (.scale ⟨9977, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨9979, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))))
      (.scale ⟨4991, 639999⟩
        (.scale ⟨9981, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨9983, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))))
    (.leaf ⟨44, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk054_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1247, 159999⟩, ⟨39, 4999⟩⟩ claim5Chunk054Tree = true := by decide +kernel

theorem claim5Chunk054 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1247, 159999⟩, ⟨39, 4999⟩⟩ .five :=
  tree_sound claim5Chunk054_ok

private def claim5Chunk055Tree : Tree :=
  (.scale ⟨1, 127⟩
    (.scale ⟨1249, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.scale ⟨2497, 319999⟩
          (.scale ⟨4993, 639999⟩
            (.scale ⟨1997, 255999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩)))
            (.scale ⟨9987, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))))
          (.scale ⟨999, 127999⟩
            (.scale ⟨9989, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩)))
            (.scale ⟨9991, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩)))))
        (.leaf ⟨44, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.scale ⟨2499, 319999⟩
          (.scale ⟨4997, 639999⟩
            (.scale ⟨9993, 1279999⟩
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨7067, 16799⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩)))
            (.leaf ⟨43, .length, false, false⟩))
          (.leaf ⟨43, .length, false, false⟩))
        (.leaf ⟨44, .unshifted, false, false⟩)))
    (.scale ⟨1251, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.leaf ⟨44, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.leaf ⟨44, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk055_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨39, 4999⟩, ⟨313, 39999⟩⟩ claim5Chunk055Tree = true := by decide +kernel

theorem claim5Chunk055 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨39, 4999⟩, ⟨313, 39999⟩⟩ .five :=
  tree_sound claim5Chunk055_ok

private def claim5Chunk056Tree : Tree :=
  (.scale ⟨627, 79999⟩
    (.scale ⟨1253, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.leaf ⟨44, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.leaf ⟨44, .unshifted, false, false⟩)))
    (.scale ⟨251, 31999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.leaf ⟨44, .unshifted, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨43, .length, false, false⟩)
        (.scale ⟨2511, 319999⟩
          (.scale ⟨5021, 639999⟩
            (.scale ⟨10041, 1279999⟩
              (.leaf ⟨44, .unshifted, false, false⟩)
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩)))
            (.scale ⟨10043, 1279999⟩
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))))
          (.scale ⟨5023, 639999⟩
            (.scale ⟨2009, 255999⟩
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩)))
            (.scale ⟨10047, 1279999⟩
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))
              (.cutoff ⟨2363, 5599⟩
                (.leaf ⟨43, .length, false, false⟩)
                (.leaf ⟨44, .unshifted, false, false⟩))))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk056_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨313, 39999⟩, ⟨157, 19999⟩⟩ claim5Chunk056Tree = true := by decide +kernel

theorem claim5Chunk056 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨313, 39999⟩, ⟨157, 19999⟩⟩ .five :=
  tree_sound claim5Chunk056_ok

private def claim5Chunk057Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨43, .length, false, false⟩)
    (.scale ⟨2513, 319999⟩
      (.scale ⟨201, 25599⟩
        (.scale ⟨10049, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨10051, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))))
      (.scale ⟨5027, 639999⟩
        (.scale ⟨10053, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨2011, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk057_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨157, 19999⟩, ⟨1257, 159999⟩⟩ claim5Chunk057Tree = true := by decide +kernel

theorem claim5Chunk057 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨157, 19999⟩, ⟨1257, 159999⟩⟩ .five :=
  tree_sound claim5Chunk057_ok

private def claim5Chunk058Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨43, .length, false, false⟩)
    (.scale ⟨503, 63999⟩
      (.scale ⟨5029, 639999⟩
        (.scale ⟨10057, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨10059, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))))
      (.scale ⟨5031, 639999⟩
        (.scale ⟨10061, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩)))
        (.scale ⟨10063, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨43, .length, false, false⟩)
            (.leaf ⟨44, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk058_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1257, 159999⟩, ⟨629, 79999⟩⟩ claim5Chunk058Tree = true := by decide +kernel

theorem claim5Chunk058 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1257, 159999⟩, ⟨629, 79999⟩⟩ .five :=
  tree_sound claim5Chunk058_ok

private def claim5Chunk059Tree : Tree :=
  (.scale ⟨1259, 159999⟩
    (.cutoff ⟨3539, 8399⟩
      (.leaf ⟨43, .length, false, false⟩)
      (.scale ⟨2517, 319999⟩
        (.scale ⟨5033, 639999⟩
          (.scale ⟨2013, 255999⟩
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩))
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨43, .length, false, false⟩)
              (.leaf ⟨44, .unshifted, false, false⟩)))
          (.leaf ⟨43, .length, false, false⟩))
        (.leaf ⟨43, .length, false, false⟩)))
    (.leaf ⟨43, .length, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk059_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨629, 79999⟩, ⟨63, 7999⟩⟩ claim5Chunk059Tree = true := by decide +kernel

theorem claim5Chunk059 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨629, 79999⟩, ⟨63, 7999⟩⟩ .five :=
  tree_sound claim5Chunk059_ok

end Erdos361.Certificates.Row23Windows
