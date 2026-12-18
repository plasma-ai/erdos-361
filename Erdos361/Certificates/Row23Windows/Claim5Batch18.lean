module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk108Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20877, 2559999⟩
      (.scale ⟨41753, 5119999⟩
        (.scale ⟨16701, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83507, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨8351, 1023999⟩
        (.scale ⟨83509, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83511, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk108_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5219, 639999⟩, ⟨10439, 1279999⟩⟩ claim5Chunk108Tree = true := by decide +kernel

theorem claim5Chunk108 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5219, 639999⟩, ⟨10439, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk108_ok

private def claim5Chunk109Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.scale ⟨20879, 2559999⟩
      (.scale ⟨41757, 5119999⟩
        (.scale ⟨83513, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16703, 2047999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41759, 5119999⟩
        (.scale ⟨83517, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83519, 10239999⟩
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨14123, 33599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk109_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10439, 1279999⟩, ⟨261, 31999⟩⟩ claim5Chunk109Tree = true := by decide +kernel

theorem claim5Chunk109 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10439, 1279999⟩, ⟨261, 31999⟩⟩ .five :=
  tree_sound claim5Chunk109_ok

private def claim5Chunk110Tree : Tree :=
  (.leaf ⟨42, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk110_ok : treeOK .five ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨261, 31999⟩⟩ claim5Chunk110Tree = true := by decide +kernel

theorem claim5Chunk110 : Box.Holds ⟨⟨3539, 8399⟩, ⟨71, 167⟩, ⟨163, 19999⟩, ⟨261, 31999⟩⟩ .five :=
  tree_sound claim5Chunk110_ok

private def claim5Chunk111Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2611, 319999⟩
      (.scale ⟨5221, 639999⟩
        (.scale ⟨10441, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.scale ⟨20881, 2559999⟩
              (.scale ⟨41761, 5119999⟩
                (.scale ⟨83521, 10239999⟩
                  (.cutoff ⟨14123, 33599⟩
                    (.leaf ⟨41, .length, false, false⟩)
                    (.leaf ⟨42, .unshifted, false, false⟩))
                  (.cutoff ⟨14123, 33599⟩
                    (.leaf ⟨41, .length, false, false⟩)
                    (.leaf ⟨42, .unshifted, false, false⟩)))
                (.scale ⟨83523, 10239999⟩
                  (.cutoff ⟨14123, 33599⟩
                    (.leaf ⟨41, .length, false, false⟩)
                    (.leaf ⟨42, .unshifted, false, false⟩))
                  (.leaf ⟨41, .length, false, false⟩)))
              (.leaf ⟨41, .length, false, false⟩))
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10443, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨5223, 639999⟩
        (.scale ⟨2089, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10447, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk111_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨261, 31999⟩, ⟨653, 79999⟩⟩ claim5Chunk111Tree = true := by decide +kernel

theorem claim5Chunk111 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨261, 31999⟩, ⟨653, 79999⟩⟩ .five :=
  tree_sound claim5Chunk111_ok

private def claim5Chunk112Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨2613, 319999⟩
      (.scale ⟨209, 25599⟩
        (.scale ⟨10449, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10451, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨5227, 639999⟩
        (.scale ⟨10453, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨2091, 255999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk112_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨653, 79999⟩, ⟨1307, 159999⟩⟩ claim5Chunk112Tree = true := by decide +kernel

theorem claim5Chunk112 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨653, 79999⟩, ⟨1307, 159999⟩⟩ .five :=
  tree_sound claim5Chunk112_ok

private def claim5Chunk113Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.scale ⟨523, 63999⟩
      (.scale ⟨5229, 639999⟩
        (.scale ⟨10457, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10459, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨5231, 639999⟩
        (.scale ⟨10461, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10463, 1279999⟩
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨7067, 16799⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))))
    (.leaf ⟨42, .unshifted, false, false⟩))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk113_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1307, 159999⟩, ⟨327, 39999⟩⟩ claim5Chunk113Tree = true := by decide +kernel

theorem claim5Chunk113 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1307, 159999⟩, ⟨327, 39999⟩⟩ .five :=
  tree_sound claim5Chunk113_ok

end Erdos361.Certificates.Row23Windows
