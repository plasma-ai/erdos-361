module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk144Tree : Tree :=
  (.cutoff ⟨3539, 8399⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨527, 63999⟩
      (.scale ⟨5269, 639999⟩
        (.scale ⟨10537, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10539, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨5271, 639999⟩
        (.scale ⟨10541, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨10543, 1279999⟩
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨2363, 5599⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk144_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1317, 159999⟩, ⟨659, 79999⟩⟩ claim5Chunk144Tree = true := by decide +kernel

theorem claim5Chunk144 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1317, 159999⟩, ⟨659, 79999⟩⟩ .five :=
  tree_sound claim5Chunk144_ok

private def claim5Chunk145Tree : Tree :=
  (.scale ⟨1319, 159999⟩
    (.cutoff ⟨3539, 8399⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.scale ⟨2637, 319999⟩
        (.scale ⟨5273, 639999⟩
          (.scale ⟨2109, 255999⟩
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.scale ⟨10547, 1279999⟩
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))))
        (.scale ⟨211, 25599⟩
          (.scale ⟨10549, 1279999⟩
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))
          (.scale ⟨10551, 1279999⟩
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))))))
    (.cutoff ⟨3539, 8399⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.scale ⟨2639, 319999⟩
        (.scale ⟨5277, 639999⟩
          (.scale ⟨10553, 1279999⟩
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩))
            (.cutoff ⟨2363, 5599⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.scale ⟨21107, 2559999⟩
                (.scale ⟨42213, 5119999⟩
                  (.scale ⟨3377, 409599⟩
                    (.cutoff ⟨2027, 4799⟩
                      (.leaf ⟨41, .length, false, false⟩)
                      (.leaf ⟨42, .unshifted, false, false⟩))
                    (.cutoff ⟨2027, 4799⟩
                      (.leaf ⟨41, .length, false, false⟩)
                      (.leaf ⟨42, .unshifted, false, false⟩)))
                  (.scale ⟨84427, 10239999⟩
                    (.cutoff ⟨2027, 4799⟩
                      (.leaf ⟨41, .length, false, false⟩)
                      (.leaf ⟨42, .unshifted, false, false⟩))
                    (.cutoff ⟨2027, 4799⟩
                      (.leaf ⟨41, .length, false, false⟩)
                      (.leaf ⟨42, .unshifted, false, false⟩))))
                (.leaf ⟨41, .length, false, false⟩))))
          (.leaf ⟨41, .length, false, false⟩))
        (.leaf ⟨41, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk145_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨659, 79999⟩, ⟨33, 3999⟩⟩ claim5Chunk145Tree = true := by decide +kernel

theorem claim5Chunk145 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨659, 79999⟩, ⟨33, 3999⟩⟩ .five :=
  tree_sound claim5Chunk145_ok

private def claim5Chunk146Tree : Tree :=
  (.scale ⟨331, 39999⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨663, 79999⟩
      (.scale ⟨53, 6399⟩
        (.leaf ⟨41, .length, false, false⟩)
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.leaf ⟨41, .length, false, false⟩)))
      (.scale ⟨1327, 159999⟩
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.leaf ⟨41, .length, false, false⟩))
        (.cutoff ⟨3539, 8399⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.leaf ⟨41, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk146_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 3999⟩, ⟨83, 9999⟩⟩ claim5Chunk146Tree = true := by decide +kernel

theorem claim5Chunk146 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 3999⟩, ⟨83, 9999⟩⟩ .five :=
  tree_sound claim5Chunk146_ok

private def claim5Chunk147Tree : Tree :=
  (.scale ⟨133, 15999⟩
    (.scale ⟨1329, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.leaf ⟨41, .length, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.leaf ⟨41, .length, false, false⟩)))
    (.scale ⟨1331, 159999⟩
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.leaf ⟨41, .length, false, false⟩))
      (.cutoff ⟨3539, 8399⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.leaf ⟨41, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk147_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 9999⟩, ⟨333, 39999⟩⟩ claim5Chunk147Tree = true := by decide +kernel

theorem claim5Chunk147 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 9999⟩, ⟨333, 39999⟩⟩ .five :=
  tree_sound claim5Chunk147_ok

private def claim5Chunk148Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk148_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨333, 39999⟩, ⟨1333, 159999⟩⟩ claim5Chunk148Tree = true := by decide +kernel

theorem claim5Chunk148 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨333, 39999⟩, ⟨1333, 159999⟩⟩ .five :=
  tree_sound claim5Chunk148_ok

private def claim5Chunk149Tree : Tree :=
  (.leaf ⟨41, .unshifted, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk149_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1333, 159999⟩, ⟨2667, 319999⟩⟩ claim5Chunk149Tree = true := by decide +kernel

theorem claim5Chunk149 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1333, 159999⟩, ⟨2667, 319999⟩⟩ .five :=
  tree_sound claim5Chunk149_ok

end Erdos361.Certificates.Row23Windows
