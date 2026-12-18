module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk318Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk318_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2143, 255999⟩, ⟨2679, 319999⟩⟩ claim5Chunk318Tree = true := by decide +kernel

theorem claim5Chunk318 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2143, 255999⟩, ⟨2679, 319999⟩⟩ .five :=
  tree_sound claim5Chunk318_ok

private def claim5Chunk319Tree : Tree :=
  (.scale ⟨42861, 5119999⟩
    (.leaf ⟨41, .unshifted, false, false⟩)
    (.scale ⟨85723, 10239999⟩
      (.leaf ⟨41, .unshifted, false, false⟩)
      (.cutoff ⟨943, 2239⟩
        (.scale ⟨171447, 20479999⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.scale ⟨68579, 8191999⟩
            (.scale ⟨685789, 81919999⟩
              (.cutoff ⟨28279, 67199⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.cutoff ⟨28279, 67199⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩)))
            (.scale ⟨685791, 81919999⟩
              (.cutoff ⟨28279, 67199⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩))
              (.cutoff ⟨28279, 67199⟩
                (.leaf ⟨40, .length, false, false⟩)
                (.leaf ⟨41, .unshifted, false, false⟩)))))
        (.leaf ⟨41, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk319_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2143, 255999⟩, ⟨21431, 2559999⟩⟩ claim5Chunk319Tree = true := by decide +kernel

theorem claim5Chunk319 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2143, 255999⟩, ⟨21431, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk319_ok

private def claim5Chunk320Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171449, 20479999⟩
      (.scale ⟨342897, 40959999⟩
        (.scale ⟨685793, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137159, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342899, 40959999⟩
        (.scale ⟨685797, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685799, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk320_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21431, 2559999⟩, ⟨3429, 409599⟩⟩ claim5Chunk320Tree = true := by decide +kernel

theorem claim5Chunk320 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨21431, 2559999⟩, ⟨3429, 409599⟩⟩ .five :=
  tree_sound claim5Chunk320_ok

private def claim5Chunk321Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171451, 20479999⟩
      (.scale ⟨342901, 40959999⟩
        (.scale ⟨685801, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685803, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342903, 40959999⟩
        (.scale ⟨137161, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685807, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk321_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨3429, 409599⟩, ⟨42863, 5119999⟩⟩ claim5Chunk321Tree = true := by decide +kernel

theorem claim5Chunk321 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨3429, 409599⟩, ⟨42863, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk321_ok

private def claim5Chunk322Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨171453, 20479999⟩
      (.scale ⟨68581, 8191999⟩
        (.scale ⟨685809, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685811, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342907, 40959999⟩
        (.scale ⟨685813, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137163, 16383999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk322_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42863, 5119999⟩, ⟨85727, 10239999⟩⟩ claim5Chunk322Tree = true := by decide +kernel

theorem claim5Chunk322 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42863, 5119999⟩, ⟨85727, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk322_ok

private def claim5Chunk323Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.scale ⟨34291, 4095999⟩
      (.scale ⟨342909, 40959999⟩
        (.scale ⟨685817, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685819, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342911, 40959999⟩
        (.scale ⟨685821, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨685823, 81919999⟩
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨28279, 67199⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk323_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85727, 10239999⟩, ⟨2679, 319999⟩⟩ claim5Chunk323Tree = true := by decide +kernel

theorem claim5Chunk323 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85727, 10239999⟩, ⟨2679, 319999⟩⟩ .five :=
  tree_sound claim5Chunk323_ok

end Erdos361.Certificates.Row23Windows
