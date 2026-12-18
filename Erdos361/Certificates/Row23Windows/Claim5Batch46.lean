module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk276Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171133, 20479999⟩
      (.scale ⟨68453, 8191999⟩
        (.scale ⟨684529, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684531, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342267, 40959999⟩
        (.scale ⟨684533, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136907, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk276_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42783, 5119999⟩, ⟨85567, 10239999⟩⟩ claim5Chunk276Tree = true := by decide +kernel

theorem claim5Chunk276 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42783, 5119999⟩, ⟨85567, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk276_ok

private def claim5Chunk277Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨34227, 4095999⟩
      (.scale ⟨342269, 40959999⟩
        (.scale ⟨684537, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684539, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342271, 40959999⟩
        (.scale ⟨684541, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684543, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk277_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85567, 10239999⟩, ⟨1337, 159999⟩⟩ claim5Chunk277Tree = true := by decide +kernel

theorem claim5Chunk277 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85567, 10239999⟩, ⟨1337, 159999⟩⟩ .five :=
  tree_sound claim5Chunk277_ok

private def claim5Chunk278Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk278_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2139, 255999⟩, ⟨1337, 159999⟩⟩ claim5Chunk278Tree = true := by decide +kernel

theorem claim5Chunk278 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨2139, 255999⟩, ⟨1337, 159999⟩⟩ .five :=
  tree_sound claim5Chunk278_ok

private def claim5Chunk279Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk279_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨1337, 159999⟩⟩ claim5Chunk279Tree = true := by decide +kernel

theorem claim5Chunk279 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨167, 19999⟩, ⟨1337, 159999⟩⟩ .five :=
  tree_sound claim5Chunk279_ok

private def claim5Chunk280Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171137, 20479999⟩
      (.scale ⟨342273, 40959999⟩
        (.scale ⟨136909, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684547, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨13691, 1638399⟩
        (.scale ⟨684549, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684551, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk280_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1337, 159999⟩, ⟨85569, 10239999⟩⟩ claim5Chunk280Tree = true := by decide +kernel

theorem claim5Chunk280 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨1337, 159999⟩, ⟨85569, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk280_ok

private def claim5Chunk281Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171139, 20479999⟩
      (.scale ⟨342277, 40959999⟩
        (.scale ⟨684553, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136911, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342279, 40959999⟩
        (.scale ⟨684557, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684559, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk281_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85569, 10239999⟩, ⟨8557, 1023999⟩⟩ claim5Chunk281Tree = true := by decide +kernel

theorem claim5Chunk281 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85569, 10239999⟩, ⟨8557, 1023999⟩⟩ .five :=
  tree_sound claim5Chunk281_ok

end Erdos361.Certificates.Row23Windows
