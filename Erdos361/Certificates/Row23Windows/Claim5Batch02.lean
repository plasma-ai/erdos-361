module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk012Tree : Tree :=
  (.scale ⟨21, 3999⟩
    (.scale ⟨209, 39999⟩
      (.scale ⟨417, 79999⟩
        (.scale ⟨833, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨65, .length, false, false⟩)
            (.leaf ⟨66, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨65, .length, false, false⟩)
            (.leaf ⟨66, .unshifted, false, false⟩)))
        (.scale ⟨167, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨65, .length, false, false⟩)
            (.leaf ⟨66, .unshifted, false, false⟩))
          (.leaf ⟨65, .length, false, false⟩)))
      (.leaf ⟨65, .length, false, false⟩))
    (.scale ⟨211, 39999⟩
      (.scale ⟨421, 79999⟩
        (.leaf ⟨65, .length, false, false⟩)
        (.scale ⟨843, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨65, .unshifted, false, false⟩)
            (.leaf ⟨65, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨64, .length, false, false⟩)
            (.leaf ⟨65, .length, false, false⟩))))
      (.scale ⟨423, 79999⟩
        (.scale ⟨169, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨64, .length, false, false⟩)
            (.leaf ⟨65, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨64, .length, false, false⟩)
            (.leaf ⟨65, .unshifted, false, false⟩)))
        (.scale ⟨847, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨64, .length, false, false⟩)
            (.leaf ⟨65, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨64, .length, false, false⟩)
            (.leaf ⟨65, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk012_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 2499⟩, ⟨53, 9999⟩⟩ claim5Chunk012Tree = true := by decide +kernel

theorem claim5Chunk012 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 2499⟩, ⟨53, 9999⟩⟩ .five :=
  tree_sound claim5Chunk012_ok

private def claim5Chunk013Tree : Tree :=
  (.scale ⟨107, 19999⟩
    (.scale ⟨213, 39999⟩
      (.leaf ⟨64, .length, false, false⟩)
      (.scale ⟨427, 79999⟩
        (.leaf ⟨64, .length, false, false⟩)
        (.scale ⟨171, 31999⟩
          (.leaf ⟨64, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨64, .unshifted, false, false⟩)
            (.leaf ⟨64, .length, false, false⟩)))))
    (.scale ⟨43, 7999⟩
      (.scale ⟨429, 79999⟩
        (.scale ⟨857, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .length, false, false⟩)
            (.leaf ⟨64, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .length, false, false⟩)
            (.leaf ⟨64, .unshifted, false, false⟩)))
        (.scale ⟨859, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .length, false, false⟩)
            (.leaf ⟨64, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .length, false, false⟩)
            (.leaf ⟨64, .unshifted, false, false⟩))))
      (.scale ⟨431, 79999⟩
        (.scale ⟨861, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .length, false, false⟩)
            (.leaf ⟨64, .unshifted, false, false⟩))
          (.leaf ⟨63, .length, false, false⟩))
        (.leaf ⟨63, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk013_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨53, 9999⟩, ⟨27, 4999⟩⟩ claim5Chunk013Tree = true := by decide +kernel

theorem claim5Chunk013 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨53, 9999⟩, ⟨27, 4999⟩⟩ .five :=
  tree_sound claim5Chunk013_ok

private def claim5Chunk014Tree : Tree :=
  (.scale ⟨109, 19999⟩
    (.scale ⟨217, 39999⟩
      (.leaf ⟨63, .length, false, false⟩)
      (.scale ⟨87, 15999⟩
        (.scale ⟨869, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .unshifted, false, false⟩)
            (.leaf ⟨63, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨63, .unshifted, false, false⟩)
            (.leaf ⟨63, .length, false, false⟩)))
        (.scale ⟨871, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨62, .length, false, false⟩)
            (.leaf ⟨63, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨62, .length, false, false⟩)
            (.leaf ⟨63, .unshifted, false, false⟩)))))
    (.scale ⟨219, 39999⟩
      (.scale ⟨437, 79999⟩
        (.scale ⟨873, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨62, .length, false, false⟩)
            (.leaf ⟨63, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨62, .length, false, false⟩)
            (.leaf ⟨63, .unshifted, false, false⟩)))
        (.scale ⟨7, 1279⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨62, .length, false, false⟩)
            (.leaf ⟨63, .unshifted, false, false⟩))
          (.leaf ⟨62, .length, false, false⟩)))
      (.leaf ⟨62, .length, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk014_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨27, 4999⟩, ⟨11, 1999⟩⟩ claim5Chunk014Tree = true := by decide +kernel

theorem claim5Chunk014 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨27, 4999⟩, ⟨11, 1999⟩⟩ .five :=
  tree_sound claim5Chunk014_ok

private def claim5Chunk015Tree : Tree :=
  (.scale ⟨221, 39999⟩
    (.scale ⟨441, 79999⟩
      (.leaf ⟨62, .length, false, false⟩)
      (.scale ⟨883, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨62, .unshifted, false, false⟩)
          (.leaf ⟨62, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨62, .unshifted, false, false⟩)
          (.leaf ⟨62, .length, false, false⟩))))
    (.scale ⟨443, 79999⟩
      (.scale ⟨177, 31999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨61, .length, false, false⟩)
          (.leaf ⟨62, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨61, .length, false, false⟩)
          (.leaf ⟨62, .unshifted, false, false⟩)))
      (.scale ⟨887, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨61, .length, false, false⟩)
          (.leaf ⟨62, .unshifted, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨61, .length, false, false⟩)
          (.leaf ⟨62, .unshifted, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk015_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨111, 19999⟩⟩ claim5Chunk015Tree = true := by decide +kernel

theorem claim5Chunk015 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨11, 1999⟩, ⟨111, 19999⟩⟩ .five :=
  tree_sound claim5Chunk015_ok

private def claim5Chunk016Tree : Tree :=
  (.scale ⟨7, 1249⟩
    (.scale ⟨223, 39999⟩
      (.scale ⟨89, 15999⟩
        (.scale ⟨889, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨61, .length, false, false⟩)
            (.leaf ⟨62, .unshifted, false, false⟩))
          (.leaf ⟨61, .length, false, false⟩))
        (.leaf ⟨61, .length, false, false⟩))
      (.leaf ⟨61, .length, false, false⟩))
    (.scale ⟨9, 1599⟩
      (.scale ⟨449, 79999⟩
        (.scale ⟨897, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨61, .unshifted, false, false⟩)
            (.leaf ⟨61, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨61, .unshifted, false, false⟩)
            (.leaf ⟨61, .length, false, false⟩)))
        (.scale ⟨899, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨61, .unshifted, false, false⟩)
            (.leaf ⟨61, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .length, false, false⟩)
            (.leaf ⟨61, .unshifted, false, false⟩))))
      (.scale ⟨451, 79999⟩
        (.scale ⟨901, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .length, false, false⟩)
            (.leaf ⟨61, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .length, false, false⟩)
            (.leaf ⟨61, .unshifted, false, false⟩)))
        (.scale ⟨903, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .length, false, false⟩)
            (.leaf ⟨61, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .length, false, false⟩)
            (.leaf ⟨61, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk016_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨111, 19999⟩, ⟨113, 19999⟩⟩ claim5Chunk016Tree = true := by decide +kernel

theorem claim5Chunk016 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨111, 19999⟩, ⟨113, 19999⟩⟩ .five :=
  tree_sound claim5Chunk016_ok

private def claim5Chunk017Tree : Tree :=
  (.scale ⟨57, 9999⟩
    (.scale ⟨227, 39999⟩
      (.leaf ⟨60, .length, false, false⟩)
      (.scale ⟨91, 15999⟩
        (.leaf ⟨60, .length, false, false⟩)
        (.scale ⟨911, 159999⟩
          (.leaf ⟨60, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .unshifted, false, false⟩)
            (.leaf ⟨60, .length, false, false⟩)))))
    (.scale ⟨229, 39999⟩
      (.scale ⟨457, 79999⟩
        (.scale ⟨913, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .unshifted, false, false⟩)
            (.leaf ⟨60, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨60, .unshifted, false, false⟩)
            (.leaf ⟨60, .length, false, false⟩)))
        (.scale ⟨183, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .length, false, false⟩)
            (.leaf ⟨60, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .length, false, false⟩)
            (.leaf ⟨60, .unshifted, false, false⟩))))
      (.scale ⟨459, 79999⟩
        (.scale ⟨917, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .length, false, false⟩)
            (.leaf ⟨60, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .length, false, false⟩)
            (.leaf ⟨60, .unshifted, false, false⟩)))
        (.scale ⟨919, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .length, false, false⟩)
            (.leaf ⟨60, .unshifted, false, false⟩))
          (.leaf ⟨59, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk017_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨113, 19999⟩, ⟨23, 3999⟩⟩ claim5Chunk017Tree = true := by decide +kernel

theorem claim5Chunk017 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨113, 19999⟩, ⟨23, 3999⟩⟩ .five :=
  tree_sound claim5Chunk017_ok

end Erdos361.Certificates.Row23Windows
