module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk324Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk324_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2679, 319999⟩, ⟨10717, 1279999⟩⟩ claim5Chunk324Tree = true := by decide +kernel

theorem claim5Chunk324 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2679, 319999⟩, ⟨10717, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk324_ok

private def claim5Chunk325Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171457, 20479999⟩
      (.scale ⟨342913, 40959999⟩
        (.scale ⟨27433, 3276799⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685827, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68583, 8191999⟩
        (.scale ⟨685829, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685831, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk325_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨85729, 10239999⟩⟩ claim5Chunk325Tree = true := by decide +kernel

theorem claim5Chunk325 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2679, 319999⟩, ⟨85729, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk325_ok

private def claim5Chunk326Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171459, 20479999⟩
      (.scale ⟨342917, 40959999⟩
        (.scale ⟨685833, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137167, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342919, 40959999⟩
        (.scale ⟨685837, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685839, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk326_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85729, 10239999⟩, ⟨8573, 1023999⟩⟩ claim5Chunk326Tree = true := by decide +kernel

theorem claim5Chunk326 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85729, 10239999⟩, ⟨8573, 1023999⟩⟩ .five :=
  tree_sound claim5Chunk326_ok

private def claim5Chunk327Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171461, 20479999⟩
      (.scale ⟨342921, 40959999⟩
        (.scale ⟨685841, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685843, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342923, 40959999⟩
        (.scale ⟨137169, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685847, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk327_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨8573, 1023999⟩, ⟨85731, 10239999⟩⟩ claim5Chunk327Tree = true := by decide +kernel

theorem claim5Chunk327 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨8573, 1023999⟩, ⟨85731, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk327_ok

private def claim5Chunk328Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171463, 20479999⟩
      (.scale ⟨13717, 1638399⟩
        (.scale ⟨685849, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685851, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342927, 40959999⟩
        (.scale ⟨685853, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137171, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk328_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85731, 10239999⟩, ⟨21433, 2559999⟩⟩ claim5Chunk328Tree = true := by decide +kernel

theorem claim5Chunk328 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85731, 10239999⟩, ⟨21433, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk328_ok

private def claim5Chunk329Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨34293, 4095999⟩
      (.scale ⟨342929, 40959999⟩
        (.scale ⟨685857, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685859, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342931, 40959999⟩
        (.scale ⟨685861, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685863, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk329_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21433, 2559999⟩, ⟨85733, 10239999⟩⟩ claim5Chunk329Tree = true := by decide +kernel

theorem claim5Chunk329 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21433, 2559999⟩, ⟨85733, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk329_ok

end Erdos361.Certificates.Row23Windows
