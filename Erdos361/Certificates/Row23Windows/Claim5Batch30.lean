module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk180Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34157, 4095999⟩
      (.scale ⟨341569, 40959999⟩
        (.scale ⟨683137, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683139, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341571, 40959999⟩
        (.scale ⟨683141, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683143, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk180_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5337, 639999⟩, ⟨85393, 10239999⟩⟩ claim5Chunk180Tree = true := by decide +kernel

theorem claim5Chunk180 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5337, 639999⟩, ⟨85393, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk180_ok

private def claim5Chunk181Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170787, 20479999⟩
      (.scale ⟨341573, 40959999⟩
        (.scale ⟨136629, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683147, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨13663, 1638399⟩
        (.scale ⟨683149, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683151, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk181_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85393, 10239999⟩, ⟨42697, 5119999⟩⟩ claim5Chunk181Tree = true := by decide +kernel

theorem claim5Chunk181 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85393, 10239999⟩, ⟨42697, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk181_ok

private def claim5Chunk182Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170789, 20479999⟩
      (.scale ⟨341577, 40959999⟩
        (.scale ⟨683153, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136631, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341579, 40959999⟩
        (.scale ⟨683157, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683159, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk182_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42697, 5119999⟩, ⟨17079, 2047999⟩⟩ claim5Chunk182Tree = true := by decide +kernel

theorem claim5Chunk182 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42697, 5119999⟩, ⟨17079, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk182_ok

private def claim5Chunk183Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170791, 20479999⟩
      (.scale ⟨341581, 40959999⟩
        (.scale ⟨683161, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683163, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341583, 40959999⟩
        (.scale ⟨136633, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683167, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk183_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17079, 2047999⟩, ⟨21349, 2559999⟩⟩ claim5Chunk183Tree = true := by decide +kernel

theorem claim5Chunk183 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17079, 2047999⟩, ⟨21349, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk183_ok

private def claim5Chunk184Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170793, 20479999⟩
      (.scale ⟨68317, 8191999⟩
        (.scale ⟨683169, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683171, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341587, 40959999⟩
        (.scale ⟨683173, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨27327, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk184_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21349, 2559999⟩, ⟨85397, 10239999⟩⟩ claim5Chunk184Tree = true := by decide +kernel

theorem claim5Chunk184 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21349, 2559999⟩, ⟨85397, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk184_ok

private def claim5Chunk185Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨34159, 4095999⟩
      (.scale ⟨341589, 40959999⟩
        (.scale ⟨683177, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683179, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341591, 40959999⟩
        (.scale ⟨683181, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683183, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk185_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85397, 10239999⟩, ⟨42699, 5119999⟩⟩ claim5Chunk185Tree = true := by decide +kernel

theorem claim5Chunk185 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85397, 10239999⟩, ⟨42699, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk185_ok

end Erdos361.Certificates.Row23Windows
