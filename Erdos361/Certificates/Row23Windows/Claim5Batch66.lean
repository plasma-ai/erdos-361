module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk396Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21537, 2559999⟩
      (.scale ⟨43073, 5119999⟩
        (.scale ⟨17229, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86147, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨1723, 204799⟩
        (.scale ⟨86149, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86151, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk396_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨10769, 1279999⟩⟩ claim5Chunk396Tree = true := by decide +kernel

theorem claim5Chunk396 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨673, 79999⟩, ⟨10769, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk396_ok

private def claim5Chunk397Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21539, 2559999⟩
      (.scale ⟨43077, 5119999⟩
        (.scale ⟨86153, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17231, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43079, 5119999⟩
        (.scale ⟨86157, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86159, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk397_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10769, 1279999⟩, ⟨1077, 127999⟩⟩ claim5Chunk397Tree = true := by decide +kernel

theorem claim5Chunk397 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10769, 1279999⟩, ⟨1077, 127999⟩⟩ .five :=
  tree_sound claim5Chunk397_ok

private def claim5Chunk398Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21541, 2559999⟩
      (.scale ⟨43081, 5119999⟩
        (.scale ⟨86161, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86163, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43083, 5119999⟩
        (.scale ⟨17233, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86167, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk398_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1077, 127999⟩, ⟨10771, 1279999⟩⟩ claim5Chunk398Tree = true := by decide +kernel

theorem claim5Chunk398 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1077, 127999⟩, ⟨10771, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk398_ok

private def claim5Chunk399Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21543, 2559999⟩
      (.scale ⟨8617, 1023999⟩
        (.scale ⟨86169, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86171, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43087, 5119999⟩
        (.scale ⟨86173, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨3447, 409599⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk399_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10771, 1279999⟩, ⟨2693, 319999⟩⟩ claim5Chunk399Tree = true := by decide +kernel

theorem claim5Chunk399 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10771, 1279999⟩, ⟨2693, 319999⟩⟩ .five :=
  tree_sound claim5Chunk399_ok

private def claim5Chunk400Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨4309, 511999⟩
      (.scale ⟨43089, 5119999⟩
        (.scale ⟨86177, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86179, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43091, 5119999⟩
        (.scale ⟨86181, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86183, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk400_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2693, 319999⟩, ⟨10773, 1279999⟩⟩ claim5Chunk400Tree = true := by decide +kernel

theorem claim5Chunk400 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2693, 319999⟩, ⟨10773, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk400_ok

private def claim5Chunk401Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21547, 2559999⟩
      (.scale ⟨43093, 5119999⟩
        (.scale ⟨17237, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86187, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8619, 1023999⟩
        (.scale ⟨86189, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86191, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk401_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10773, 1279999⟩, ⟨5387, 639999⟩⟩ claim5Chunk401Tree = true := by decide +kernel

theorem claim5Chunk401 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10773, 1279999⟩, ⟨5387, 639999⟩⟩ .five :=
  tree_sound claim5Chunk401_ok

end Erdos361.Certificates.Row23Windows
