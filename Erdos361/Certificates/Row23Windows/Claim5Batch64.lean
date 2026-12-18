module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk384Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk384_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1343, 159999⟩, ⟨21, 2499⟩⟩ claim5Chunk384Tree = true := by decide +kernel

theorem claim5Chunk384 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1343, 159999⟩, ⟨21, 2499⟩⟩ .five :=
  tree_sound claim5Chunk384_ok

private def claim5Chunk385Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk385_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨21, 2499⟩, ⟨269, 31999⟩⟩ claim5Chunk385Tree = true := by decide +kernel

theorem claim5Chunk385 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨21, 2499⟩, ⟨269, 31999⟩⟩ .five :=
  tree_sound claim5Chunk385_ok

private def claim5Chunk386Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk386_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨269, 31999⟩, ⟨673, 79999⟩⟩ claim5Chunk386Tree = true := by decide +kernel

theorem claim5Chunk386 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨269, 31999⟩, ⟨673, 79999⟩⟩ .five :=
  tree_sound claim5Chunk386_ok

private def claim5Chunk387Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21521, 2559999⟩
      (.scale ⟨43041, 5119999⟩
        (.scale ⟨86081, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86083, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43043, 5119999⟩
        (.scale ⟨17217, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86087, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk387_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨269, 31999⟩, ⟨10761, 1279999⟩⟩ claim5Chunk387Tree = true := by decide +kernel

theorem claim5Chunk387 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨269, 31999⟩, ⟨10761, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk387_ok

private def claim5Chunk388Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21523, 2559999⟩
      (.scale ⟨8609, 1023999⟩
        (.scale ⟨86089, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86091, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43047, 5119999⟩
        (.scale ⟨86093, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17219, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk388_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10761, 1279999⟩, ⟨5381, 639999⟩⟩ claim5Chunk388Tree = true := by decide +kernel

theorem claim5Chunk388 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10761, 1279999⟩, ⟨5381, 639999⟩⟩ .five :=
  tree_sound claim5Chunk388_ok

private def claim5Chunk389Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨861, 102399⟩
      (.scale ⟨43049, 5119999⟩
        (.scale ⟨86097, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86099, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43051, 5119999⟩
        (.scale ⟨86101, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86103, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk389_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5381, 639999⟩, ⟨10763, 1279999⟩⟩ claim5Chunk389Tree = true := by decide +kernel

theorem claim5Chunk389 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5381, 639999⟩, ⟨10763, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk389_ok

end Erdos361.Certificates.Row23Windows
