module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk270Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171121, 20479999⟩
      (.scale ⟨342241, 40959999⟩
        (.scale ⟨684481, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684483, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342243, 40959999⟩
        (.scale ⟨136897, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684487, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk270_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2139, 255999⟩, ⟨85561, 10239999⟩⟩ claim5Chunk270Tree = true := by decide +kernel

theorem claim5Chunk270 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨2139, 255999⟩, ⟨85561, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk270_ok

private def claim5Chunk271Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171123, 20479999⟩
      (.scale ⟨68449, 8191999⟩
        (.scale ⟨684489, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684491, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342247, 40959999⟩
        (.scale ⟨684493, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136899, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk271_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85561, 10239999⟩, ⟨42781, 5119999⟩⟩ claim5Chunk271Tree = true := by decide +kernel

theorem claim5Chunk271 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85561, 10239999⟩, ⟨42781, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk271_ok

private def claim5Chunk272Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨1369, 163839⟩
      (.scale ⟨342249, 40959999⟩
        (.scale ⟨684497, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684499, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342251, 40959999⟩
        (.scale ⟨684501, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684503, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk272_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42781, 5119999⟩, ⟨85563, 10239999⟩⟩ claim5Chunk272Tree = true := by decide +kernel

theorem claim5Chunk272 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42781, 5119999⟩, ⟨85563, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk272_ok

private def claim5Chunk273Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171127, 20479999⟩
      (.scale ⟨342253, 40959999⟩
        (.scale ⟨136901, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684507, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68451, 8191999⟩
        (.scale ⟨684509, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684511, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk273_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85563, 10239999⟩, ⟨21391, 2559999⟩⟩ claim5Chunk273Tree = true := by decide +kernel

theorem claim5Chunk273 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85563, 10239999⟩, ⟨21391, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk273_ok

private def claim5Chunk274Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171129, 20479999⟩
      (.scale ⟨342257, 40959999⟩
        (.scale ⟨684513, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136903, 16383999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342259, 40959999⟩
        (.scale ⟨684517, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684519, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk274_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21391, 2559999⟩, ⟨17113, 2047999⟩⟩ claim5Chunk274Tree = true := by decide +kernel

theorem claim5Chunk274 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21391, 2559999⟩, ⟨17113, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk274_ok

private def claim5Chunk275Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171131, 20479999⟩
      (.scale ⟨342261, 40959999⟩
        (.scale ⟨684521, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684523, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨342263, 40959999⟩
        (.scale ⟨27381, 3276799⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨684527, 81919999⟩
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨9419, 22399⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk275_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17113, 2047999⟩, ⟨42783, 5119999⟩⟩ claim5Chunk275Tree = true := by decide +kernel

theorem claim5Chunk275 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨17113, 2047999⟩, ⟨42783, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk275_ok

end Erdos361.Certificates.Row23Windows
