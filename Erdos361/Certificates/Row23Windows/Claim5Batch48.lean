module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk288Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk288_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨1337, 159999⟩, ⟨10697, 1279999⟩⟩ claim5Chunk288Tree = true := by decide +kernel

theorem claim5Chunk288 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨1337, 159999⟩, ⟨10697, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk288_ok

private def claim5Chunk289Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171153, 20479999⟩
      (.scale ⟨68461, 8191999⟩
        (.scale ⟨684609, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684611, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342307, 40959999⟩
        (.scale ⟨684613, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136923, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk289_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10697, 1279999⟩, ⟨85577, 10239999⟩⟩ claim5Chunk289Tree = true := by decide +kernel

theorem claim5Chunk289 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10697, 1279999⟩, ⟨85577, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk289_ok

private def claim5Chunk290Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨34231, 4095999⟩
      (.scale ⟨342309, 40959999⟩
        (.scale ⟨684617, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684619, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342311, 40959999⟩
        (.scale ⟨684621, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684623, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk290_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85577, 10239999⟩, ⟨42789, 5119999⟩⟩ claim5Chunk290Tree = true := by decide +kernel

theorem claim5Chunk290 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85577, 10239999⟩, ⟨42789, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk290_ok

private def claim5Chunk291Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171157, 20479999⟩
      (.scale ⟨342313, 40959999⟩
        (.scale ⟨5477, 655359⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684627, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68463, 8191999⟩
        (.scale ⟨684629, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684631, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk291_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42789, 5119999⟩, ⟨85579, 10239999⟩⟩ claim5Chunk291Tree = true := by decide +kernel

theorem claim5Chunk291 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42789, 5119999⟩, ⟨85579, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk291_ok

private def claim5Chunk292Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171159, 20479999⟩
      (.scale ⟨342317, 40959999⟩
        (.scale ⟨684633, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136927, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342319, 40959999⟩
        (.scale ⟨684637, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684639, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk292_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85579, 10239999⟩, ⟨4279, 511999⟩⟩ claim5Chunk292Tree = true := by decide +kernel

theorem claim5Chunk292 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85579, 10239999⟩, ⟨4279, 511999⟩⟩ .five :=
  tree_sound claim5Chunk292_ok

private def claim5Chunk293Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171161, 20479999⟩
      (.scale ⟨342321, 40959999⟩
        (.scale ⟨684641, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684643, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342323, 40959999⟩
        (.scale ⟨136929, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684647, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk293_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4279, 511999⟩, ⟨85581, 10239999⟩⟩ claim5Chunk293Tree = true := by decide +kernel

theorem claim5Chunk293 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨4279, 511999⟩, ⟨85581, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk293_ok

end Erdos361.Certificates.Row23Windows
