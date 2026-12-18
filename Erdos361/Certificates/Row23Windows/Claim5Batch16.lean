module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk096Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨4171, 511999⟩
      (.scale ⟨41709, 5119999⟩
        (.scale ⟨83417, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83419, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41711, 5119999⟩
        (.scale ⟨83421, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83423, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk096_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10427, 1279999⟩, ⟨2607, 319999⟩⟩ claim5Chunk096Tree = true := by decide +kernel

theorem claim5Chunk096 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10427, 1279999⟩, ⟨2607, 319999⟩⟩ .five :=
  tree_sound claim5Chunk096_ok

private def claim5Chunk097Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20857, 2559999⟩
      (.scale ⟨41713, 5119999⟩
        (.scale ⟨3337, 409599⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83427, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨8343, 1023999⟩
        (.scale ⟨83429, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83431, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk097_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2607, 319999⟩, ⟨10429, 1279999⟩⟩ claim5Chunk097Tree = true := by decide +kernel

theorem claim5Chunk097 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2607, 319999⟩, ⟨10429, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk097_ok

private def claim5Chunk098Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20859, 2559999⟩
      (.scale ⟨41717, 5119999⟩
        (.scale ⟨83433, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16687, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41719, 5119999⟩
        (.scale ⟨83437, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83439, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk098_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10429, 1279999⟩, ⟨1043, 127999⟩⟩ claim5Chunk098Tree = true := by decide +kernel

theorem claim5Chunk098 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10429, 1279999⟩, ⟨1043, 127999⟩⟩ .five :=
  tree_sound claim5Chunk098_ok

private def claim5Chunk099Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20861, 2559999⟩
      (.scale ⟨41721, 5119999⟩
        (.scale ⟨83441, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83443, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41723, 5119999⟩
        (.scale ⟨16689, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83447, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk099_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1043, 127999⟩, ⟨10431, 1279999⟩⟩ claim5Chunk099Tree = true := by decide +kernel

theorem claim5Chunk099 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1043, 127999⟩, ⟨10431, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk099_ok

private def claim5Chunk100Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20863, 2559999⟩
      (.scale ⟨1669, 204799⟩
        (.scale ⟨83449, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83451, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41727, 5119999⟩
        (.scale ⟨83453, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16691, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk100_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10431, 1279999⟩, ⟨163, 19999⟩⟩ claim5Chunk100Tree = true := by decide +kernel

theorem claim5Chunk100 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10431, 1279999⟩, ⟨163, 19999⟩⟩ .five :=
  tree_sound claim5Chunk100_ok

private def claim5Chunk101Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk101_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1303, 159999⟩, ⟨163, 19999⟩⟩ claim5Chunk101Tree = true := by decide +kernel

theorem claim5Chunk101 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1303, 159999⟩, ⟨163, 19999⟩⟩ .five :=
  tree_sound claim5Chunk101_ok

end Erdos361.Certificates.Row23Windows
