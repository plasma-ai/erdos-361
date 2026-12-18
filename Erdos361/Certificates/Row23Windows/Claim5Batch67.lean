module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk402Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21549, 2559999⟩
      (.scale ⟨43097, 5119999⟩
        (.scale ⟨86193, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨17239, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43099, 5119999⟩
        (.scale ⟨86197, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86199, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk402_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5387, 639999⟩, ⟨431, 51199⟩⟩ claim5Chunk402Tree = true := by decide +kernel

theorem claim5Chunk402 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨5387, 639999⟩, ⟨431, 51199⟩⟩ .five :=
  tree_sound claim5Chunk402_ok

private def claim5Chunk403Tree : Tree :=
  (.cutoff ⟨2363, 5599⟩
    (.scale ⟨21551, 2559999⟩
      (.scale ⟨43101, 5119999⟩
        (.scale ⟨86201, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86203, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨43103, 5119999⟩
        (.scale ⟨17241, 2047999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨86207, 10239999⟩
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨14167, 33599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))))
    (.leaf ⟨41, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk403_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨431, 51199⟩, ⟨1347, 159999⟩⟩ claim5Chunk403Tree = true := by decide +kernel

theorem claim5Chunk403 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨431, 51199⟩, ⟨1347, 159999⟩⟩ .five :=
  tree_sound claim5Chunk403_ok

private def claim5Chunk404Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨539, 63999⟩
      (.scale ⟨5389, 639999⟩
        (.scale ⟨10777, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.scale ⟨21553, 2559999⟩
              (.scale ⟨8621, 1023999⟩
                (.scale ⟨86209, 10239999⟩
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩)))
                (.scale ⟨86211, 10239999⟩
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))))
              (.scale ⟨43107, 5119999⟩
                (.scale ⟨86213, 10239999⟩
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩)))
                (.scale ⟨17243, 2047999⟩
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩))
                  (.cutoff ⟨14167, 33599⟩
                    (.leaf ⟨40, .length, false, false⟩)
                    (.leaf ⟨41, .unshifted, false, false⟩)))))
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10779, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨5391, 639999⟩
        (.scale ⟨10781, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10783, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk404_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1347, 159999⟩, ⟨337, 39999⟩⟩ claim5Chunk404Tree = true := by decide +kernel

theorem claim5Chunk404 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1347, 159999⟩, ⟨337, 39999⟩⟩ .five :=
  tree_sound claim5Chunk404_ok

private def claim5Chunk405Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨2697, 319999⟩
      (.scale ⟨5393, 639999⟩
        (.scale ⟨2157, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10787, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨1079, 127999⟩
        (.scale ⟨10789, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10791, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk405_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨337, 39999⟩, ⟨1349, 159999⟩⟩ claim5Chunk405Tree = true := by decide +kernel

theorem claim5Chunk405 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨337, 39999⟩, ⟨1349, 159999⟩⟩ .five :=
  tree_sound claim5Chunk405_ok

private def claim5Chunk406Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨2699, 319999⟩
      (.scale ⟨5397, 639999⟩
        (.scale ⟨10793, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨2159, 255999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨5399, 639999⟩
        (.scale ⟨10797, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨10799, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk406_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1349, 159999⟩, ⟨27, 3199⟩⟩ claim5Chunk406Tree = true := by decide +kernel

theorem claim5Chunk406 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1349, 159999⟩, ⟨27, 3199⟩⟩ .five :=
  tree_sound claim5Chunk406_ok

private def claim5Chunk407Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk407_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨27, 3199⟩, ⟨1351, 159999⟩⟩ claim5Chunk407Tree = true := by decide +kernel

theorem claim5Chunk407 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨27, 3199⟩, ⟨1351, 159999⟩⟩ .five :=
  tree_sound claim5Chunk407_ok

end Erdos361.Certificates.Row23Windows
