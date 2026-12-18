module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk354Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨4289, 511999⟩
      (.scale ⟨42889, 5119999⟩
        (.scale ⟨85777, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85779, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42891, 5119999⟩
        (.scale ⟨85781, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85783, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk354_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5361, 639999⟩, ⟨10723, 1279999⟩⟩ claim5Chunk354Tree = true := by decide +kernel

theorem claim5Chunk354 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5361, 639999⟩, ⟨10723, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk354_ok

private def claim5Chunk355Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21447, 2559999⟩
      (.scale ⟨42893, 5119999⟩
        (.scale ⟨17157, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85787, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8579, 1023999⟩
        (.scale ⟨85789, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85791, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk355_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10723, 1279999⟩, ⟨2681, 319999⟩⟩ claim5Chunk355Tree = true := by decide +kernel

theorem claim5Chunk355 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10723, 1279999⟩, ⟨2681, 319999⟩⟩ .five :=
  tree_sound claim5Chunk355_ok

private def claim5Chunk356Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21449, 2559999⟩
      (.scale ⟨42897, 5119999⟩
        (.scale ⟨85793, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17159, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42899, 5119999⟩
        (.scale ⟨85797, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85799, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk356_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2681, 319999⟩, ⟨429, 51199⟩⟩ claim5Chunk356Tree = true := by decide +kernel

theorem claim5Chunk356 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2681, 319999⟩, ⟨429, 51199⟩⟩ .five :=
  tree_sound claim5Chunk356_ok

private def claim5Chunk357Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21451, 2559999⟩
      (.scale ⟨42901, 5119999⟩
        (.scale ⟨85801, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85803, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42903, 5119999⟩
        (.scale ⟨17161, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85807, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk357_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨429, 51199⟩, ⟨5363, 639999⟩⟩ claim5Chunk357Tree = true := by decide +kernel

theorem claim5Chunk357 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨429, 51199⟩, ⟨5363, 639999⟩⟩ .five :=
  tree_sound claim5Chunk357_ok

private def claim5Chunk358Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21453, 2559999⟩
      (.scale ⟨8581, 1023999⟩
        (.scale ⟨85809, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85811, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42907, 5119999⟩
        (.scale ⟨85813, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17163, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk358_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5363, 639999⟩, ⟨10727, 1279999⟩⟩ claim5Chunk358Tree = true := by decide +kernel

theorem claim5Chunk358 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5363, 639999⟩, ⟨10727, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk358_ok

private def claim5Chunk359Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨4291, 511999⟩
      (.scale ⟨42909, 5119999⟩
        (.scale ⟨85817, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85819, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42911, 5119999⟩
        (.scale ⟨85821, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85823, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk359_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10727, 1279999⟩, ⟨1341, 159999⟩⟩ claim5Chunk359Tree = true := by decide +kernel

theorem claim5Chunk359 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10727, 1279999⟩, ⟨1341, 159999⟩⟩ .five :=
  tree_sound claim5Chunk359_ok

end Erdos361.Certificates.Row23Windows
