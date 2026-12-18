module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk150Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk150_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2667, 319999⟩, ⟨1067, 127999⟩⟩ claim5Chunk150Tree = true := by decide +kernel

theorem claim5Chunk150 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2667, 319999⟩, ⟨1067, 127999⟩⟩ .five :=
  tree_sound claim5Chunk150_ok

private def claim5Chunk151Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨21341, 2559999⟩
      (.leaf ⟨41, .unshifted, false, false⟩)
      (.scale ⟨42683, 5119999⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.scale ⟨85367, 10239999⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.cutoff ⟨14123, 33599⟩
            (.scale ⟨34147, 4095999⟩
              (.scale ⟨341469, 40959999⟩
                (.scale ⟨682937, 81919999⟩
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩)))
                (.scale ⟨682939, 81919999⟩
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))))
              (.scale ⟨341471, 40959999⟩
                (.scale ⟨682941, 81919999⟩
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩)))
                (.scale ⟨682943, 81919999⟩
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨5647, 13439⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩)))))
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk151_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1067, 127999⟩, ⟨10671, 1279999⟩⟩ claim5Chunk151Tree = true := by decide +kernel

theorem claim5Chunk151 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1067, 127999⟩, ⟨10671, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk151_ok

private def claim5Chunk152Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170737, 20479999⟩
      (.scale ⟨341473, 40959999⟩
        (.scale ⟨136589, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682947, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨13659, 1638399⟩
        (.scale ⟨682949, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682951, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk152_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10671, 1279999⟩, ⟨85369, 10239999⟩⟩ claim5Chunk152Tree = true := by decide +kernel

theorem claim5Chunk152 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨10671, 1279999⟩, ⟨85369, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk152_ok

private def claim5Chunk153Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170739, 20479999⟩
      (.scale ⟨341477, 40959999⟩
        (.scale ⟨682953, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨136591, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341479, 40959999⟩
        (.scale ⟨682957, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682959, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk153_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85369, 10239999⟩, ⟨8537, 1023999⟩⟩ claim5Chunk153Tree = true := by decide +kernel

theorem claim5Chunk153 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85369, 10239999⟩, ⟨8537, 1023999⟩⟩ .five :=
  tree_sound claim5Chunk153_ok

private def claim5Chunk154Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170741, 20479999⟩
      (.scale ⟨341481, 40959999⟩
        (.scale ⟨682961, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682963, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341483, 40959999⟩
        (.scale ⟨136593, 16383999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682967, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk154_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8537, 1023999⟩, ⟨85371, 10239999⟩⟩ claim5Chunk154Tree = true := by decide +kernel

theorem claim5Chunk154 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨8537, 1023999⟩, ⟨85371, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk154_ok

private def claim5Chunk155Tree : Tree :=
  (.cutoff ⟨14123, 33599⟩
    (.scale ⟨170743, 20479999⟩
      (.scale ⟨68297, 8191999⟩
        (.scale ⟨682969, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨682971, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨341487, 40959999⟩
        (.scale ⟨682973, 81919999⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨27319, 3276799⟩
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨5647, 13439⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk155_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85371, 10239999⟩, ⟨21343, 2559999⟩⟩ claim5Chunk155Tree = true := by decide +kernel

theorem claim5Chunk155 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨85371, 10239999⟩, ⟨21343, 2559999⟩⟩ .five :=
  tree_sound claim5Chunk155_ok

end Erdos361.Certificates.Row23Windows
