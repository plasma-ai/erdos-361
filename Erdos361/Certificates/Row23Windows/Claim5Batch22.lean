module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk132Tree : Tree :=
  (.leaf ⟨41, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk132_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1313, 159999⟩, ⟨657, 79999⟩⟩ claim5Chunk132Tree = true := by decide +kernel

theorem claim5Chunk132 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1313, 159999⟩, ⟨657, 79999⟩⟩ .five :=
  tree_sound claim5Chunk132_ok

private def claim5Chunk133Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk133_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1313, 159999⟩, ⟨2627, 319999⟩⟩ claim5Chunk133Tree = true := by decide +kernel

theorem claim5Chunk133 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1313, 159999⟩, ⟨2627, 319999⟩⟩ .five :=
  tree_sound claim5Chunk133_ok

private def claim5Chunk134Tree : Tree :=
  (.scale ⟨10509, 1279999⟩
    (.leaf ⟨42, .unshifted, false, false⟩)
    (.cutoff ⟨2363, 5599⟩
      (.scale ⟨21019, 2559999⟩
        (.scale ⟨42037, 5119999⟩
          (.leaf ⟨42, .unshifted, false, false⟩)
          (.scale ⟨3363, 409599⟩
            (.leaf ⟨42, .unshifted, false, false⟩)
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))))
        (.scale ⟨42039, 5119999⟩
          (.scale ⟨84077, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.scale ⟨84079, 10239999⟩
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨14167, 33599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))))
      (.leaf ⟨42, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk134_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2627, 319999⟩, ⟨1051, 127999⟩⟩ claim5Chunk134Tree = true := by decide +kernel

theorem claim5Chunk134 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2627, 319999⟩, ⟨1051, 127999⟩⟩ .five :=
  tree_sound claim5Chunk134_ok

private def claim5Chunk135Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21021, 2559999⟩
      (.scale ⟨42041, 5119999⟩
        (.scale ⟨84081, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84083, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨42043, 5119999⟩
        (.scale ⟨16817, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84087, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk135_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1051, 127999⟩, ⟨10511, 1279999⟩⟩ claim5Chunk135Tree = true := by decide +kernel

theorem claim5Chunk135 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1051, 127999⟩, ⟨10511, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk135_ok

private def claim5Chunk136Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21023, 2559999⟩
      (.scale ⟨8409, 1023999⟩
        (.scale ⟨84089, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨84091, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨42047, 5119999⟩
        (.scale ⟨84093, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16819, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk136_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10511, 1279999⟩, ⟨657, 79999⟩⟩ claim5Chunk136Tree = true := by decide +kernel

theorem claim5Chunk136 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10511, 1279999⟩, ⟨657, 79999⟩⟩ .five :=
  tree_sound claim5Chunk136_ok

private def claim5Chunk137Tree : Tree :=
  (.leaf ⟨41, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk137_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨657, 79999⟩, ⟨263, 31999⟩⟩ claim5Chunk137Tree = true := by decide +kernel

theorem claim5Chunk137 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨657, 79999⟩, ⟨263, 31999⟩⟩ .five :=
  tree_sound claim5Chunk137_ok

end Erdos361.Certificates.Row23Windows
