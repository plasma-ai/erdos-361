module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk066Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20377, 2559999⟩
      (.scale ⟨40753, 5119999⟩
        (.scale ⟨16301, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81507, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨8151, 1023999⟩
        (.scale ⟨81509, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81511, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk066_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2547, 319999⟩, ⟨10189, 1279999⟩⟩ claim5Chunk066Tree = true := by decide +kernel

theorem claim5Chunk066 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2547, 319999⟩, ⟨10189, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk066_ok

private def claim5Chunk067Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20379, 2559999⟩
      (.scale ⟨40757, 5119999⟩
        (.scale ⟨81513, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨16303, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨40759, 5119999⟩
        (.scale ⟨81517, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81519, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk067_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10189, 1279999⟩, ⟨1019, 127999⟩⟩ claim5Chunk067Tree = true := by decide +kernel

theorem claim5Chunk067 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10189, 1279999⟩, ⟨1019, 127999⟩⟩ .five :=
  tree_sound claim5Chunk067_ok

private def claim5Chunk068Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20381, 2559999⟩
      (.scale ⟨40761, 5119999⟩
        (.scale ⟨81521, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81523, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨40763, 5119999⟩
        (.scale ⟨3261, 409599⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81527, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk068_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1019, 127999⟩, ⟨10191, 1279999⟩⟩ claim5Chunk068Tree = true := by decide +kernel

theorem claim5Chunk068 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1019, 127999⟩, ⟨10191, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk068_ok

private def claim5Chunk069Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20383, 2559999⟩
      (.scale ⟨8153, 1023999⟩
        (.scale ⟨81529, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨81531, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))))
      (.scale ⟨40767, 5119999⟩
        (.scale ⟨81533, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))
        (.scale ⟨16307, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨42, .length, false, false⟩)
            (.leaf ⟨43, .unshifted, false, false⟩)))))
    (.leaf ⟨43, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk069_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10191, 1279999⟩, ⟨637, 79999⟩⟩ claim5Chunk069Tree = true := by decide +kernel

theorem claim5Chunk069 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10191, 1279999⟩, ⟨637, 79999⟩⟩ .five :=
  tree_sound claim5Chunk069_ok

private def claim5Chunk070Tree : Tree :=
  (.leaf ⟨43, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk070_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1273, 159999⟩, ⟨637, 79999⟩⟩ claim5Chunk070Tree = true := by decide +kernel

theorem claim5Chunk070 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1273, 159999⟩, ⟨637, 79999⟩⟩ .five :=
  tree_sound claim5Chunk070_ok

private def claim5Chunk071Tree : Tree :=
  (.scale ⟨5097, 639999⟩
    (.scale ⟨10193, 1279999⟩
      (.cutoff ⟨7067, 16799⟩
        (.scale ⟨4077, 511999⟩
          (.scale ⟨40769, 5119999⟩
            (.scale ⟨81537, 10239999⟩
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩)))
            (.scale ⟨81539, 10239999⟩
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))))
          (.scale ⟨40771, 5119999⟩
            (.scale ⟨81541, 10239999⟩
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩)))
            (.scale ⟨81543, 10239999⟩
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩)))))
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.scale ⟨20387, 2559999⟩
          (.scale ⟨40773, 5119999⟩
            (.scale ⟨16309, 2047999⟩
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩)))
            (.scale ⟨81547, 10239999⟩
              (.cutoff ⟨14123, 33599⟩
                (.leaf ⟨42, .length, false, false⟩)
                (.leaf ⟨43, .unshifted, false, false⟩))
              (.leaf ⟨42, .length, false, false⟩)))
          (.leaf ⟨42, .length, false, false⟩))
        (.leaf ⟨43, .unshifted, false, false⟩)))
    (.scale ⟨2039, 255999⟩
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))
      (.cutoff ⟨7067, 16799⟩
        (.leaf ⟨42, .length, false, false⟩)
        (.leaf ⟨43, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk071_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨637, 79999⟩, ⟨2549, 319999⟩⟩ claim5Chunk071Tree = true := by decide +kernel

theorem claim5Chunk071 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨637, 79999⟩, ⟨2549, 319999⟩⟩ .five :=
  tree_sound claim5Chunk071_ok

end Erdos361.Certificates.Row23Windows
