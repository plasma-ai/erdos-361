module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk414Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21619, 2559999⟩
      (.scale ⟨43237, 5119999⟩
        (.scale ⟨86473, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨3459, 409599⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43239, 5119999⟩
        (.scale ⟨86477, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86479, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk414_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10809, 1279999⟩, ⟨1081, 127999⟩⟩ claim5Chunk414Tree = true := by decide +kernel

theorem claim5Chunk414 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10809, 1279999⟩, ⟨1081, 127999⟩⟩ .five :=
  tree_sound claim5Chunk414_ok

private def claim5Chunk415Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21621, 2559999⟩
      (.scale ⟨43241, 5119999⟩
        (.scale ⟨86481, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86483, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43243, 5119999⟩
        (.scale ⟨17297, 2047999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86487, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk415_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1081, 127999⟩, ⟨10811, 1279999⟩⟩ claim5Chunk415Tree = true := by decide +kernel

theorem claim5Chunk415 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨1081, 127999⟩, ⟨10811, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk415_ok

private def claim5Chunk416Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21623, 2559999⟩
      (.scale ⟨8649, 1023999⟩
        (.scale ⟨86489, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86491, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43247, 5119999⟩
        (.scale ⟨86493, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17299, 2047999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk416_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10811, 1279999⟩, ⟨2703, 319999⟩⟩ claim5Chunk416Tree = true := by decide +kernel

theorem claim5Chunk416 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10811, 1279999⟩, ⟨2703, 319999⟩⟩ .five :=
  tree_sound claim5Chunk416_ok

private def claim5Chunk417Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨173, 20479⟩
      (.scale ⟨43249, 5119999⟩
        (.scale ⟨86497, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86499, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43251, 5119999⟩
        (.scale ⟨86501, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86503, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk417_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2703, 319999⟩, ⟨10813, 1279999⟩⟩ claim5Chunk417Tree = true := by decide +kernel

theorem claim5Chunk417 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨2703, 319999⟩, ⟨10813, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk417_ok

private def claim5Chunk418Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨21627, 2559999⟩
      (.scale ⟨43253, 5119999⟩
        (.scale ⟨17301, 2047999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86507, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨8651, 1023999⟩
        (.scale ⟨86509, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86511, 10239999⟩
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2027, 4799⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk418_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10813, 1279999⟩, ⟨5407, 639999⟩⟩ claim5Chunk418Tree = true := by decide +kernel

theorem claim5Chunk418 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨10813, 1279999⟩, ⟨5407, 639999⟩⟩ .five :=
  tree_sound claim5Chunk418_ok

private def claim5Chunk419Tree : Tree :=
  (.scale ⟨2163, 255999⟩
    (.cutoff ⟨2363, 5599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨21629, 2559999⟩
        (.scale ⟨43257, 5119999⟩
          (.scale ⟨86513, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨17303, 2047999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨43259, 5119999⟩
          (.scale ⟨86517, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨86519, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))))
    (.cutoff ⟨2363, 5599⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨21631, 2559999⟩
        (.scale ⟨43261, 5119999⟩
          (.scale ⟨86521, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))
          (.scale ⟨86523, 10239999⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))))
        (.scale ⟨43263, 5119999⟩
          (.scale ⟨3461, 409599⟩
            (.cutoff ⟨2027, 4799⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.leaf ⟨40, .length, false, false⟩))
          (.leaf ⟨40, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk419_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5407, 639999⟩, ⟨169, 19999⟩⟩ claim5Chunk419Tree = true := by decide +kernel

theorem claim5Chunk419 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5407, 639999⟩, ⟨169, 19999⟩⟩ .five :=
  tree_sound claim5Chunk419_ok

end Erdos361.Certificates.Row23Windows
