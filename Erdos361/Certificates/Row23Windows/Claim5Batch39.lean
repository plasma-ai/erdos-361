module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk234Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk234_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨667, 79999⟩, ⟨267, 31999⟩⟩ claim5Chunk234Tree = true := by decide +kernel

theorem claim5Chunk234 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨667, 79999⟩, ⟨267, 31999⟩⟩ .five :=
  tree_sound claim5Chunk234_ok

private def claim5Chunk235Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170881, 20479999⟩
      (.scale ⟨341761, 40959999⟩
        (.scale ⟨683521, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683523, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341763, 40959999⟩
        (.scale ⟨27341, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683527, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk235_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨267, 31999⟩, ⟨85441, 10239999⟩⟩ claim5Chunk235Tree = true := by decide +kernel

theorem claim5Chunk235 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨267, 31999⟩, ⟨85441, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk235_ok

private def claim5Chunk236Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170883, 20479999⟩
      (.scale ⟨68353, 8191999⟩
        (.scale ⟨683529, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨683531, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341767, 40959999⟩
        (.scale ⟨683533, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136707, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk236_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85441, 10239999⟩, ⟨42721, 5119999⟩⟩ claim5Chunk236Tree = true := by decide +kernel

theorem claim5Chunk236 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85441, 10239999⟩, ⟨42721, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk236_ok

private def claim5Chunk237Tree : Tree :=
  (.scale ⟨85443, 10239999⟩
    (.cutoff ⟨14123, 33599⟩
      (.scale ⟨34177, 4095999⟩
        (.scale ⟨341769, 40959999⟩
          (.scale ⟨683537, 81919999⟩
            (.cutoff ⟨5647, 13439⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨5647, 13439⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨683539, 81919999⟩
            (.cutoff ⟨5647, 13439⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨5647, 13439⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨341771, 40959999⟩
          (.scale ⟨683541, 81919999⟩
            (.cutoff ⟨5647, 13439⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.leaf ⟨40, .length, false, false⟩))
          (.leaf ⟨40, .length, false, false⟩)))
      (.leaf ⟨41, .unshifted, false, false⟩))
    (.cutoff ⟨14123, 33599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.leaf ⟨41, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk237_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42721, 5119999⟩, ⟨21361, 2559999⟩⟩ claim5Chunk237Tree = true := by decide +kernel

theorem claim5Chunk237 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨42721, 5119999⟩, ⟨21361, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk237_ok

private def claim5Chunk238Tree : Tree :=
  (.scale ⟨42723, 5119999⟩
    (.scale ⟨17089, 2047999⟩
      (.cutoff ⟨14123, 33599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨14123, 33599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩)))
    (.scale ⟨85447, 10239999⟩
      (.cutoff ⟨14123, 33599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨14123, 33599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk238_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21361, 2559999⟩, ⟨10681, 1279999⟩⟩ claim5Chunk238Tree = true := by decide +kernel

theorem claim5Chunk238 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨21361, 2559999⟩, ⟨10681, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk238_ok

private def claim5Chunk239Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk239_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨267, 31999⟩, ⟨10681, 1279999⟩⟩ claim5Chunk239Tree = true := by decide +kernel

theorem claim5Chunk239 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨267, 31999⟩, ⟨10681, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk239_ok

end Erdos361.Certificates.Row23Windows
