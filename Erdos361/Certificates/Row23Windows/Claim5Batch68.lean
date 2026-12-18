module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk408Tree : Tree :=
  (.scale ⟨5401, 639999⟩
    (.scale ⟨10801, 1279999⟩
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩)))
    (.scale ⟨10803, 1279999⟩
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨2363, 5599⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk408_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨27, 3199⟩, ⟨2701, 319999⟩⟩ claim5Chunk408Tree = true := by decide +kernel

theorem claim5Chunk408 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨27, 3199⟩, ⟨2701, 319999⟩⟩ .five :=
  tree_sound claim5Chunk408_ok

private def claim5Chunk409Tree : Tree :=
  (.scale ⟨2161, 255999⟩
    (.cutoff ⟨2363, 5599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨21609, 2559999⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.scale ⟨43219, 5119999⟩
          (.scale ⟨86437, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨86439, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))))
    (.cutoff ⟨2363, 5599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨21611, 2559999⟩
        (.scale ⟨43221, 5119999⟩
          (.scale ⟨86441, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨86443, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨43223, 5119999⟩
          (.scale ⟨17289, 2047999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨86447, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk409_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2701, 319999⟩, ⟨5403, 639999⟩⟩ claim5Chunk409Tree = true := by decide +kernel

theorem claim5Chunk409 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2701, 319999⟩, ⟨5403, 639999⟩⟩ .five :=
  tree_sound claim5Chunk409_ok

private def claim5Chunk410Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21613, 2559999⟩
      (.scale ⟨1729, 204799⟩
        (.scale ⟨86449, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86451, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43227, 5119999⟩
        (.scale ⟨86453, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17291, 2047999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk410_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5403, 639999⟩, ⟨10807, 1279999⟩⟩ claim5Chunk410Tree = true := by decide +kernel

theorem claim5Chunk410 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5403, 639999⟩, ⟨10807, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk410_ok

private def claim5Chunk411Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨4323, 511999⟩
      (.scale ⟨43229, 5119999⟩
        (.scale ⟨86457, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86459, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43231, 5119999⟩
        (.scale ⟨86461, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86463, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk411_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10807, 1279999⟩, ⟨1351, 159999⟩⟩ claim5Chunk411Tree = true := by decide +kernel

theorem claim5Chunk411 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10807, 1279999⟩, ⟨1351, 159999⟩⟩ .five :=
  tree_sound claim5Chunk411_ok

private def claim5Chunk412Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk412_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1351, 159999⟩, ⟨169, 19999⟩⟩ claim5Chunk412Tree = true := by decide +kernel

theorem claim5Chunk412 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1351, 159999⟩, ⟨169, 19999⟩⟩ .five :=
  tree_sound claim5Chunk412_ok

private def claim5Chunk413Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21617, 2559999⟩
      (.scale ⟨43233, 5119999⟩
        (.scale ⟨17293, 2047999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86467, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8647, 1023999⟩
        (.scale ⟨86469, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86471, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk413_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1351, 159999⟩, ⟨10809, 1279999⟩⟩ claim5Chunk413Tree = true := by decide +kernel

theorem claim5Chunk413 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1351, 159999⟩, ⟨10809, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk413_ok

end Erdos361.Certificates.Row23Windows
