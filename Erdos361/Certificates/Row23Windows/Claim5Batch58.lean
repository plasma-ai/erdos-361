module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk348Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171499, 20479999⟩
      (.scale ⟨342997, 40959999⟩
        (.scale ⟨685993, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137199, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342999, 40959999⟩
        (.scale ⟨685997, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685999, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk348_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85749, 10239999⟩, ⟨343, 40959⟩⟩ claim5Chunk348Tree = true := by decide +kernel

theorem claim5Chunk348 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85749, 10239999⟩, ⟨343, 40959⟩⟩ .five :=
  tree_sound claim5Chunk348_ok

private def claim5Chunk349Tree : Tree :=
  (.scale ⟨85751, 10239999⟩
    (.cutoff ⟨943, 2239⟩
      (.scale ⟨171501, 20479999⟩
        (.scale ⟨343001, 40959999⟩
          (.scale ⟨686001, 81919999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨686003, 81919999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨343003, 40959999⟩
          (.scale ⟨137201, 16383999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨686007, 81919999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))))
      (.leaf ⟨41, .unshifted, false, false⟩))
    (.cutoff ⟨943, 2239⟩
      (.scale ⟨171503, 20479999⟩
        (.scale ⟨68601, 8191999⟩
          (.scale ⟨686009, 81919999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨686011, 81919999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨343007, 40959999⟩
          (.scale ⟨686013, 81919999⟩
            (.cutoff ⟨28279, 67199⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.leaf ⟨40, .length, false, false⟩))
          (.leaf ⟨40, .length, false, false⟩)))
      (.leaf ⟨41, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk349_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨343, 40959⟩, ⟨10719, 1279999⟩⟩ claim5Chunk349Tree = true := by decide +kernel

theorem claim5Chunk349 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨343, 40959⟩, ⟨10719, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk349_ok

private def claim5Chunk350Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21439, 2559999⟩
      (.scale ⟨42877, 5119999⟩
        (.scale ⟨85753, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17151, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42879, 5119999⟩
        (.scale ⟨85757, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85759, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk350_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10719, 1279999⟩, ⟨67, 7999⟩⟩ claim5Chunk350Tree = true := by decide +kernel

theorem claim5Chunk350 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10719, 1279999⟩, ⟨67, 7999⟩⟩ .five :=
  tree_sound claim5Chunk350_ok

private def claim5Chunk351Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk351_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1339, 159999⟩, ⟨67, 7999⟩⟩ claim5Chunk351Tree = true := by decide +kernel

theorem claim5Chunk351 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1339, 159999⟩, ⟨67, 7999⟩⟩ .five :=
  tree_sound claim5Chunk351_ok

private def claim5Chunk352Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21441, 2559999⟩
      (.scale ⟨42881, 5119999⟩
        (.scale ⟨85761, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85763, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42883, 5119999⟩
        (.scale ⟨17153, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85767, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk352_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨67, 7999⟩, ⟨10721, 1279999⟩⟩ claim5Chunk352Tree = true := by decide +kernel

theorem claim5Chunk352 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨67, 7999⟩, ⟨10721, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk352_ok

private def claim5Chunk353Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21443, 2559999⟩
      (.scale ⟨8577, 1023999⟩
        (.scale ⟨85769, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85771, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42887, 5119999⟩
        (.scale ⟨85773, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨3431, 409599⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk353_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10721, 1279999⟩, ⟨5361, 639999⟩⟩ claim5Chunk353Tree = true := by decide +kernel

theorem claim5Chunk353 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10721, 1279999⟩, ⟨5361, 639999⟩⟩ .five :=
  tree_sound claim5Chunk353_ok

end Erdos361.Certificates.Row23Windows
