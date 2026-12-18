module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk360Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk360_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨67, 7999⟩, ⟨1341, 159999⟩⟩ claim5Chunk360Tree = true := by decide +kernel

theorem claim5Chunk360 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨67, 7999⟩, ⟨1341, 159999⟩⟩ .five :=
  tree_sound claim5Chunk360_ok

private def claim5Chunk361Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21457, 2559999⟩
      (.scale ⟨42913, 5119999⟩
        (.scale ⟨3433, 409599⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85827, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8583, 1023999⟩
        (.scale ⟨85829, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85831, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk361_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1341, 159999⟩, ⟨10729, 1279999⟩⟩ claim5Chunk361Tree = true := by decide +kernel

theorem claim5Chunk361 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1341, 159999⟩, ⟨10729, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk361_ok

private def claim5Chunk362Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21459, 2559999⟩
      (.scale ⟨42917, 5119999⟩
        (.scale ⟨85833, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17167, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42919, 5119999⟩
        (.scale ⟨85837, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85839, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk362_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10729, 1279999⟩, ⟨1073, 127999⟩⟩ claim5Chunk362Tree = true := by decide +kernel

theorem claim5Chunk362 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10729, 1279999⟩, ⟨1073, 127999⟩⟩ .five :=
  tree_sound claim5Chunk362_ok

private def claim5Chunk363Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21461, 2559999⟩
      (.scale ⟨42921, 5119999⟩
        (.scale ⟨85841, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85843, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42923, 5119999⟩
        (.scale ⟨17169, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85847, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk363_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1073, 127999⟩, ⟨10731, 1279999⟩⟩ claim5Chunk363Tree = true := by decide +kernel

theorem claim5Chunk363 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1073, 127999⟩, ⟨10731, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk363_ok

private def claim5Chunk364Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21463, 2559999⟩
      (.scale ⟨1717, 204799⟩
        (.scale ⟨85849, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85851, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42927, 5119999⟩
        (.scale ⟨85853, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17171, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk364_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10731, 1279999⟩, ⟨2683, 319999⟩⟩ claim5Chunk364Tree = true := by decide +kernel

theorem claim5Chunk364 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10731, 1279999⟩, ⟨2683, 319999⟩⟩ .five :=
  tree_sound claim5Chunk364_ok

private def claim5Chunk365Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨4293, 511999⟩
      (.scale ⟨42929, 5119999⟩
        (.scale ⟨85857, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85859, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42931, 5119999⟩
        (.scale ⟨85861, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85863, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk365_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2683, 319999⟩, ⟨10733, 1279999⟩⟩ claim5Chunk365Tree = true := by decide +kernel

theorem claim5Chunk365 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2683, 319999⟩, ⟨10733, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk365_ok

end Erdos361.Certificates.Row23Windows
