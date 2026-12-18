module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk246Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨171, 20479⟩
      (.scale ⟨42749, 5119999⟩
        (.scale ⟨85497, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85499, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42751, 5119999⟩
        (.scale ⟨85501, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85503, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk246_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10687, 1279999⟩, ⟨167, 19999⟩⟩ claim5Chunk246Tree = true := by decide +kernel

theorem claim5Chunk246 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10687, 1279999⟩, ⟨167, 19999⟩⟩ .five :=
  tree_sound claim5Chunk246_ok

private def claim5Chunk247Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk247_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨267, 31999⟩, ⟨167, 19999⟩⟩ claim5Chunk247Tree = true := by decide +kernel

theorem claim5Chunk247 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨267, 31999⟩, ⟨167, 19999⟩⟩ .five :=
  tree_sound claim5Chunk247_ok

private def claim5Chunk248Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21377, 2559999⟩
      (.scale ⟨42753, 5119999⟩
        (.scale ⟨17101, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85507, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8551, 1023999⟩
        (.scale ⟨85509, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85511, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk248_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨167, 19999⟩, ⟨10689, 1279999⟩⟩ claim5Chunk248Tree = true := by decide +kernel

theorem claim5Chunk248 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨167, 19999⟩, ⟨10689, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk248_ok

private def claim5Chunk249Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21379, 2559999⟩
      (.scale ⟨42757, 5119999⟩
        (.scale ⟨85513, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17103, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42759, 5119999⟩
        (.scale ⟨85517, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85519, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk249_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10689, 1279999⟩, ⟨1069, 127999⟩⟩ claim5Chunk249Tree = true := by decide +kernel

theorem claim5Chunk249 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10689, 1279999⟩, ⟨1069, 127999⟩⟩ .five :=
  tree_sound claim5Chunk249_ok

private def claim5Chunk250Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21381, 2559999⟩
      (.scale ⟨42761, 5119999⟩
        (.scale ⟨85521, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85523, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42763, 5119999⟩
        (.scale ⟨3421, 409599⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85527, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk250_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1069, 127999⟩, ⟨10691, 1279999⟩⟩ claim5Chunk250Tree = true := by decide +kernel

theorem claim5Chunk250 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1069, 127999⟩, ⟨10691, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk250_ok

private def claim5Chunk251Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21383, 2559999⟩
      (.scale ⟨8553, 1023999⟩
        (.scale ⟨85529, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨85531, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨42767, 5119999⟩
        (.scale ⟨85533, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17107, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk251_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10691, 1279999⟩, ⟨2673, 319999⟩⟩ claim5Chunk251Tree = true := by decide +kernel

theorem claim5Chunk251 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10691, 1279999⟩, ⟨2673, 319999⟩⟩ .five :=
  tree_sound claim5Chunk251_ok

end Erdos361.Certificates.Row23Windows
