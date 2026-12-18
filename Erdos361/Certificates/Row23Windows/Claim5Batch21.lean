module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk126Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20953, 2559999⟩
      (.scale ⟨8381, 1023999⟩
        (.scale ⟨83809, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83811, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41907, 5119999⟩
        (.scale ⟨83813, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16763, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk126_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2619, 319999⟩, ⟨10477, 1279999⟩⟩ claim5Chunk126Tree = true := by decide +kernel

theorem claim5Chunk126 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2619, 319999⟩, ⟨10477, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk126_ok

private def claim5Chunk127Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨4191, 511999⟩
      (.scale ⟨41909, 5119999⟩
        (.scale ⟨83817, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83819, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41911, 5119999⟩
        (.scale ⟨83821, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83823, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk127_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10477, 1279999⟩, ⟨5239, 639999⟩⟩ claim5Chunk127Tree = true := by decide +kernel

theorem claim5Chunk127 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10477, 1279999⟩, ⟨5239, 639999⟩⟩ .five :=
  tree_sound claim5Chunk127_ok

private def claim5Chunk128Tree : Tree :=
  (.scale ⟨10479, 1279999⟩
    (.cutoff ⟨7067, 16799⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.scale ⟨20957, 2559999⟩
        (.scale ⟨41913, 5119999⟩
          (.scale ⟨3353, 409599⟩
            (.cutoff ⟨943, 2239⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.leaf ⟨41, .length, false, false⟩))
          (.leaf ⟨41, .length, false, false⟩))
        (.leaf ⟨41, .length, false, false⟩)))
    (.leaf ⟨41, .length, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk128_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5239, 639999⟩, ⟨131, 15999⟩⟩ claim5Chunk128Tree = true := by decide +kernel

theorem claim5Chunk128 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5239, 639999⟩, ⟨131, 15999⟩⟩ .five :=
  tree_sound claim5Chunk128_ok

private def claim5Chunk129Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk129_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1309, 159999⟩, ⟨131, 15999⟩⟩ claim5Chunk129Tree = true := by decide +kernel

theorem claim5Chunk129 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1309, 159999⟩, ⟨131, 15999⟩⟩ .five :=
  tree_sound claim5Chunk129_ok

private def claim5Chunk130Tree : Tree :=
  (.scale ⟨1311, 159999⟩
    (.cutoff ⟨3539, 8399⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.leaf ⟨42, .unshifted, false, false⟩))
    (.cutoff ⟨3539, 8399⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.leaf ⟨42, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk130_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨131, 15999⟩, ⟨41, 4999⟩⟩ claim5Chunk130Tree = true := by decide +kernel

theorem claim5Chunk130 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨131, 15999⟩, ⟨41, 4999⟩⟩ .five :=
  tree_sound claim5Chunk130_ok

private def claim5Chunk131Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk131_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨41, 4999⟩, ⟨1313, 159999⟩⟩ claim5Chunk131Tree = true := by decide +kernel

theorem claim5Chunk131 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨41, 4999⟩, ⟨1313, 159999⟩⟩ .five :=
  tree_sound claim5Chunk131_ok

end Erdos361.Certificates.Row23Windows
