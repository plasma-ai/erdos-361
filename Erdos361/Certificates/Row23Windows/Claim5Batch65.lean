module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk390Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21527, 2559999⟩
      (.scale ⟨43053, 5119999⟩
        (.scale ⟨17221, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86107, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8611, 1023999⟩
        (.scale ⟨86109, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86111, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk390_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10763, 1279999⟩, ⟨2691, 319999⟩⟩ claim5Chunk390Tree = true := by decide +kernel

theorem claim5Chunk390 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10763, 1279999⟩, ⟨2691, 319999⟩⟩ .five :=
  tree_sound claim5Chunk390_ok

private def claim5Chunk391Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21529, 2559999⟩
      (.scale ⟨43057, 5119999⟩
        (.scale ⟨86113, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17223, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43059, 5119999⟩
        (.scale ⟨86117, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86119, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk391_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2691, 319999⟩, ⟨2153, 255999⟩⟩ claim5Chunk391Tree = true := by decide +kernel

theorem claim5Chunk391 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2691, 319999⟩, ⟨2153, 255999⟩⟩ .five :=
  tree_sound claim5Chunk391_ok

private def claim5Chunk392Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21531, 2559999⟩
      (.scale ⟨43061, 5119999⟩
        (.scale ⟨86121, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86123, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43063, 5119999⟩
        (.scale ⟨689, 81919⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86127, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk392_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2153, 255999⟩, ⟨5383, 639999⟩⟩ claim5Chunk392Tree = true := by decide +kernel

theorem claim5Chunk392 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2153, 255999⟩, ⟨5383, 639999⟩⟩ .five :=
  tree_sound claim5Chunk392_ok

private def claim5Chunk393Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21533, 2559999⟩
      (.scale ⟨8613, 1023999⟩
        (.scale ⟨86129, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86131, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43067, 5119999⟩
        (.scale ⟨86133, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17227, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk393_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5383, 639999⟩, ⟨10767, 1279999⟩⟩ claim5Chunk393Tree = true := by decide +kernel

theorem claim5Chunk393 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5383, 639999⟩, ⟨10767, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk393_ok

private def claim5Chunk394Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨4307, 511999⟩
      (.scale ⟨43069, 5119999⟩
        (.scale ⟨86137, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86139, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43071, 5119999⟩
        (.scale ⟨86141, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86143, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk394_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10767, 1279999⟩, ⟨673, 79999⟩⟩ claim5Chunk394Tree = true := by decide +kernel

theorem claim5Chunk394 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10767, 1279999⟩, ⟨673, 79999⟩⟩ .five :=
  tree_sound claim5Chunk394_ok

private def claim5Chunk395Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk395_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨673, 79999⟩, ⟨1347, 159999⟩⟩ claim5Chunk395Tree = true := by decide +kernel

theorem claim5Chunk395 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨673, 79999⟩, ⟨1347, 159999⟩⟩ .five :=
  tree_sound claim5Chunk395_ok

end Erdos361.Certificates.Row23Windows
