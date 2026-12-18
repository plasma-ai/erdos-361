module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk120Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20943, 2559999⟩
      (.scale ⟨8377, 1023999⟩
        (.scale ⟨83769, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83771, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41887, 5119999⟩
        (.scale ⟨83773, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨3351, 409599⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk120_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10471, 1279999⟩, ⟨1309, 159999⟩⟩ claim5Chunk120Tree = true := by decide +kernel

theorem claim5Chunk120 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10471, 1279999⟩, ⟨1309, 159999⟩⟩ .five :=
  tree_sound claim5Chunk120_ok

private def claim5Chunk121Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk121_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨327, 39999⟩, ⟨1309, 159999⟩⟩ claim5Chunk121Tree = true := by decide +kernel

theorem claim5Chunk121 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨327, 39999⟩, ⟨1309, 159999⟩⟩ .five :=
  tree_sound claim5Chunk121_ok

private def claim5Chunk122Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨4189, 511999⟩
      (.scale ⟨41889, 5119999⟩
        (.scale ⟨83777, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83779, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41891, 5119999⟩
        (.scale ⟨83781, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83783, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk122_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1309, 159999⟩, ⟨10473, 1279999⟩⟩ claim5Chunk122Tree = true := by decide +kernel

theorem claim5Chunk122 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1309, 159999⟩, ⟨10473, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk122_ok

private def claim5Chunk123Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20947, 2559999⟩
      (.scale ⟨41893, 5119999⟩
        (.scale ⟨16757, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83787, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨8379, 1023999⟩
        (.scale ⟨83789, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83791, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk123_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10473, 1279999⟩, ⟨5237, 639999⟩⟩ claim5Chunk123Tree = true := by decide +kernel

theorem claim5Chunk123 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10473, 1279999⟩, ⟨5237, 639999⟩⟩ .five :=
  tree_sound claim5Chunk123_ok

private def claim5Chunk124Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20949, 2559999⟩
      (.scale ⟨41897, 5119999⟩
        (.scale ⟨83793, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16759, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41899, 5119999⟩
        (.scale ⟨83797, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83799, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk124_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5237, 639999⟩, ⟨419, 51199⟩⟩ claim5Chunk124Tree = true := by decide +kernel

theorem claim5Chunk124 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5237, 639999⟩, ⟨419, 51199⟩⟩ .five :=
  tree_sound claim5Chunk124_ok

private def claim5Chunk125Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20951, 2559999⟩
      (.scale ⟨41901, 5119999⟩
        (.scale ⟨83801, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83803, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41903, 5119999⟩
        (.scale ⟨16761, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83807, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk125_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨419, 51199⟩, ⟨2619, 319999⟩⟩ claim5Chunk125Tree = true := by decide +kernel

theorem claim5Chunk125 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨419, 51199⟩, ⟨2619, 319999⟩⟩ .five :=
  tree_sound claim5Chunk125_ok

end Erdos361.Certificates.Row23Windows
