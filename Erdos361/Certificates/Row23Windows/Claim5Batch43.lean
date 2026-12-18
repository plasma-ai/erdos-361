module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk258Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171101, 20479999⟩
      (.scale ⟨342201, 40959999⟩
        (.scale ⟨684401, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684403, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342203, 40959999⟩
        (.scale ⟨136881, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684407, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk258_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1711, 204799⟩, ⟨85551, 10239999⟩⟩ claim5Chunk258Tree = true := by decide +kernel

theorem claim5Chunk258 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1711, 204799⟩, ⟨85551, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk258_ok

private def claim5Chunk259Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171103, 20479999⟩
      (.scale ⟨68441, 8191999⟩
        (.scale ⟨684409, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684411, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342207, 40959999⟩
        (.scale ⟨684413, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136883, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk259_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85551, 10239999⟩, ⟨5347, 639999⟩⟩ claim5Chunk259Tree = true := by decide +kernel

theorem claim5Chunk259 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85551, 10239999⟩, ⟨5347, 639999⟩⟩ .five :=
  tree_sound claim5Chunk259_ok

private def claim5Chunk260Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk260_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10693, 1279999⟩, ⟨5347, 639999⟩⟩ claim5Chunk260Tree = true := by decide +kernel

theorem claim5Chunk260 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10693, 1279999⟩, ⟨5347, 639999⟩⟩ .five :=
  tree_sound claim5Chunk260_ok

private def claim5Chunk261Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨34221, 4095999⟩
      (.scale ⟨342209, 40959999⟩
        (.scale ⟨684417, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684419, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342211, 40959999⟩
        (.scale ⟨684421, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684423, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk261_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5347, 639999⟩, ⟨85553, 10239999⟩⟩ claim5Chunk261Tree = true := by decide +kernel

theorem claim5Chunk261 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5347, 639999⟩, ⟨85553, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk261_ok

private def claim5Chunk262Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171107, 20479999⟩
      (.scale ⟨342213, 40959999⟩
        (.scale ⟨27377, 3276799⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684427, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68443, 8191999⟩
        (.scale ⟨684429, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684431, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk262_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85553, 10239999⟩, ⟨42777, 5119999⟩⟩ claim5Chunk262Tree = true := by decide +kernel

theorem claim5Chunk262 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85553, 10239999⟩, ⟨42777, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk262_ok

private def claim5Chunk263Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171109, 20479999⟩
      (.scale ⟨342217, 40959999⟩
        (.scale ⟨684433, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136887, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342219, 40959999⟩
        (.scale ⟨684437, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684439, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk263_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42777, 5119999⟩, ⟨17111, 2047999⟩⟩ claim5Chunk263Tree = true := by decide +kernel

theorem claim5Chunk263 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42777, 5119999⟩, ⟨17111, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk263_ok

end Erdos361.Certificates.Row23Windows
