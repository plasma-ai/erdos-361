module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.seven` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim7Chunk030Tree : Tree :=
  (.scale ⟨33, 799⟩
    (.scale ⟨41, 999⟩
      (.scale ⟨817, 19999⟩
        (.scale ⟨51, 1249⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.leaf ⟨8, .unshifted, false, false⟩))
        (.scale ⟨409, 9999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨819, 19999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))
      (.scale ⟨411, 9999⟩
        (.scale ⟨821, 19999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.leaf ⟨8, .unshifted, false, false⟩))
        (.scale ⟨823, 19999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨103, 2499⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩)))))
    (.scale ⟨83, 1999⟩
      (.scale ⟨827, 19999⟩
        (.scale ⟨413, 9999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.leaf ⟨8, .unshifted, false, false⟩))
        (.scale ⟨207, 4999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨829, 19999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))
      (.scale ⟨833, 19999⟩
        (.scale ⟨831, 19999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨26, 624⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩)))
        (.scale ⟨417, 9999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨167, 3999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk030_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 3999⟩, ⟨209, 4999⟩⟩ claim7Chunk030Tree = true := by decide +kernel

theorem claim7Chunk030 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨163, 3999⟩, ⟨209, 4999⟩⟩ .seven :=
  tree_sound claim7Chunk030_ok

private def claim7Chunk031Tree : Tree :=
  (.scale ⟨847, 19999⟩
    (.scale ⟨841, 19999⟩
      (.scale ⟨419, 9999⟩
        (.scale ⟨837, 19999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.leaf ⟨8, .unshifted, false, false⟩))
        (.scale ⟨839, 19999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨21, 499⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))
      (.scale ⟨211, 4999⟩
        (.scale ⟨421, 9999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨843, 19999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩)))
        (.scale ⟨169, 3999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨423, 9999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩)))))
    (.scale ⟨213, 4999⟩
      (.scale ⟨849, 19999⟩
        (.scale ⟨53, 1249⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.leaf ⟨8, .unshifted, false, false⟩))
        (.scale ⟨17, 399⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨851, 19999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))
      (.scale ⟨171, 3999⟩
        (.scale ⟨853, 19999⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨427, 9999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩)))
        (.scale ⟨107, 2499⟩
          (.leaf ⟨8, .unshifted, false, false⟩)
          (.scale ⟨857, 19999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk031_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨209, 4999⟩, ⟨3, 69⟩⟩ claim7Chunk031Tree = true := by decide +kernel

theorem claim7Chunk031 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨209, 4999⟩, ⟨3, 69⟩⟩ .seven :=
  tree_sound claim7Chunk031_ok

end Erdos361.Certificates.Row23Windows
