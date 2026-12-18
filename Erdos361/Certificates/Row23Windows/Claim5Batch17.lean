module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk102Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨4173, 511999⟩
      (.scale ⟨41729, 5119999⟩
        (.scale ⟨83457, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83459, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41731, 5119999⟩
        (.scale ⟨83461, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83463, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk102_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨163, 19999⟩, ⟨10433, 1279999⟩⟩ claim5Chunk102Tree = true := by decide +kernel

theorem claim5Chunk102 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨163, 19999⟩, ⟨10433, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk102_ok

private def claim5Chunk103Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20867, 2559999⟩
      (.scale ⟨41733, 5119999⟩
        (.scale ⟨16693, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83467, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨8347, 1023999⟩
        (.scale ⟨83469, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83471, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk103_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10433, 1279999⟩, ⟨5217, 639999⟩⟩ claim5Chunk103Tree = true := by decide +kernel

theorem claim5Chunk103 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10433, 1279999⟩, ⟨5217, 639999⟩⟩ .five :=
  tree_sound claim5Chunk103_ok

private def claim5Chunk104Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20869, 2559999⟩
      (.scale ⟨41737, 5119999⟩
        (.scale ⟨83473, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨3339, 409599⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41739, 5119999⟩
        (.scale ⟨83477, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83479, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk104_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5217, 639999⟩, ⟨2087, 255999⟩⟩ claim5Chunk104Tree = true := by decide +kernel

theorem claim5Chunk104 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5217, 639999⟩, ⟨2087, 255999⟩⟩ .five :=
  tree_sound claim5Chunk104_ok

private def claim5Chunk105Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20871, 2559999⟩
      (.scale ⟨41741, 5119999⟩
        (.scale ⟨83481, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83483, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41743, 5119999⟩
        (.scale ⟨16697, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83487, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk105_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2087, 255999⟩, ⟨2609, 319999⟩⟩ claim5Chunk105Tree = true := by decide +kernel

theorem claim5Chunk105 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2087, 255999⟩, ⟨2609, 319999⟩⟩ .five :=
  tree_sound claim5Chunk105_ok

private def claim5Chunk106Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20873, 2559999⟩
      (.scale ⟨8349, 1023999⟩
        (.scale ⟨83489, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83491, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41747, 5119999⟩
        (.scale ⟨83493, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16699, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk106_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2609, 319999⟩, ⟨10437, 1279999⟩⟩ claim5Chunk106Tree = true := by decide +kernel

theorem claim5Chunk106 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2609, 319999⟩, ⟨10437, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk106_ok

private def claim5Chunk107Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨167, 20479⟩
      (.scale ⟨41749, 5119999⟩
        (.scale ⟨83497, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83499, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41751, 5119999⟩
        (.scale ⟨83501, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83503, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk107_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10437, 1279999⟩, ⟨5219, 639999⟩⟩ claim5Chunk107Tree = true := by decide +kernel

theorem claim5Chunk107 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10437, 1279999⟩, ⟨5219, 639999⟩⟩ .five :=
  tree_sound claim5Chunk107_ok

end Erdos361.Certificates.Row23Windows
