module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.seven` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim7Chunk000Tree : Tree :=
  (.scale ⟨9, 999⟩
    (.scale ⟨7, 799⟩
      (.scale ⟨43, 4999⟩
        (.scale ⟨171, 19999⟩
          (.leaf ⟨42, .half, true, false⟩)
          (.leaf ⟨42, .half, true, false⟩))
        (.scale ⟨173, 19999⟩
          (.leaf ⟨42, .length, true, false⟩)
          (.scale ⟨87, 9999⟩
            (.leaf ⟨42, .length, true, false⟩)
            (.leaf ⟨41, .half, true, false⟩))))
      (.scale ⟨177, 19999⟩
        (.scale ⟨11, 1249⟩
          (.leaf ⟨41, .half, true, false⟩)
          (.leaf ⟨41, .length, true, false⟩))
        (.scale ⟨89, 9999⟩
          (.leaf ⟨41, .length, true, false⟩)
          (.scale ⟨179, 19999⟩
            (.leaf ⟨40, .half, true, false⟩)
            (.leaf ⟨40, .half, true, false⟩)))))
    (.scale ⟨37, 3999⟩
      (.scale ⟨91, 9999⟩
        (.scale ⟨181, 19999⟩
          (.leaf ⟨40, .length, true, false⟩)
          (.leaf ⟨40, .length, true, false⟩))
        (.scale ⟨183, 19999⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.scale ⟨23, 2499⟩
            (.leaf ⟨39, .half, true, false⟩)
            (.leaf ⟨40, .length, true, false⟩))))
      (.scale ⟨47, 4999⟩
        (.scale ⟨93, 9999⟩
          (.leaf ⟨39, .length, true, false⟩)
          (.scale ⟨187, 19999⟩
            (.leaf ⟨40, .unshifted, false, false⟩)
            (.leaf ⟨38, .half, true, false⟩)))
        (.scale ⟨189, 19999⟩
          (.leaf ⟨38, .half, true, false⟩)
          (.scale ⟨19, 1999⟩
            (.leaf ⟨38, .length, true, false⟩)
            (.leaf ⟨38, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk000_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨191, 19999⟩⟩ claim7Chunk000Tree = true := by decide +kernel

theorem claim7Chunk000 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 1999⟩, ⟨191, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk000_ok

private def claim7Chunk001Tree : Tree :=
  (.scale ⟨101, 9999⟩
    (.scale ⟨49, 4999⟩
      (.scale ⟨193, 19999⟩
        (.scale ⟨6, 624⟩
          (.leaf ⟨39, .unshifted, false, false⟩)
          (.leaf ⟨37, .half, true, false⟩))
        (.scale ⟨97, 9999⟩
          (.leaf ⟨38, .length, true, false⟩)
          (.scale ⟨39, 3999⟩
            (.leaf ⟨37, .length, true, false⟩)
            (.leaf ⟨37, .length, true, false⟩))))
      (.scale ⟨199, 19999⟩
        (.scale ⟨197, 19999⟩
          (.leaf ⟨38, .unshifted, false, false⟩)
          (.scale ⟨99, 9999⟩
            (.leaf ⟨36, .half, true, false⟩)
            (.leaf ⟨37, .length, true, false⟩)))
        (.scale ⟨1, 99⟩
          (.leaf ⟨36, .length, true, false⟩)
          (.scale ⟨201, 19999⟩
            (.leaf ⟨36, .length, true, false⟩)
            (.leaf ⟨37, .unshifted, false, false⟩)))))
    (.scale ⟨207, 19999⟩
      (.scale ⟨51, 4999⟩
        (.scale ⟨203, 19999⟩
          (.leaf ⟨35, .half, true, false⟩)
          (.leaf ⟨35, .half, true, false⟩))
        (.scale ⟨41, 3999⟩
          (.leaf ⟨36, .length, true, false⟩)
          (.scale ⟨103, 9999⟩
            (.leaf ⟨35, .length, true, false⟩)
            (.leaf ⟨36, .unshifted, false, false⟩))))
      (.scale ⟨21, 1999⟩
        (.scale ⟨13, 1249⟩
          (.leaf ⟨36, .unshifted, false, false⟩)
          (.scale ⟨209, 19999⟩
            (.leaf ⟨34, .half, true, false⟩)
            (.leaf ⟨35, .length, true, false⟩)))
        (.scale ⟨211, 19999⟩
          (.leaf ⟨34, .length, true, false⟩)
          (.scale ⟨53, 4999⟩
            (.leaf ⟨34, .length, true, false⟩)
            (.leaf ⟨35, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk001_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨191, 19999⟩, ⟨213, 19999⟩⟩ claim7Chunk001Tree = true := by decide +kernel

theorem claim7Chunk001 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨191, 19999⟩, ⟨213, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk001_ok

private def claim7Chunk002Tree : Tree :=
  (.scale ⟨223, 19999⟩
    (.scale ⟨109, 9999⟩
      (.scale ⟨43, 3999⟩
        (.scale ⟨107, 9999⟩
          (.leaf ⟨35, .unshifted, false, false⟩)
          (.leaf ⟨33, .half, true, false⟩))
        (.scale ⟨27, 2499⟩
          (.leaf ⟨34, .length, true, false⟩)
          (.scale ⟨217, 19999⟩
            (.leaf ⟨33, .length, true, false⟩)
            (.leaf ⟨33, .length, true, false⟩))))
      (.scale ⟨11, 999⟩
        (.scale ⟨219, 19999⟩
          (.leaf ⟨34, .unshifted, false, false⟩)
          (.leaf ⟨34, .unshifted, false, false⟩))
        (.scale ⟨221, 19999⟩
          (.leaf ⟨32, .half, true, false⟩)
          (.scale ⟨111, 9999⟩
            (.leaf ⟨33, .length, true, false⟩)
            (.leaf ⟨33, .length, true, false⟩)))))
    (.scale ⟨57, 4999⟩
      (.scale ⟨9, 799⟩
        (.scale ⟨7, 624⟩
          (.leaf ⟨32, .length, true, false⟩)
          (.leaf ⟨33, .unshifted, false, false⟩))
        (.scale ⟨113, 9999⟩
          (.leaf ⟨33, .unshifted, false, false⟩)
          (.scale ⟨227, 19999⟩
            (.leaf ⟨31, .half, true, false⟩)
            (.leaf ⟨32, .length, true, false⟩))))
      (.scale ⟨231, 19999⟩
        (.scale ⟨229, 19999⟩
          (.leaf ⟨32, .length, true, false⟩)
          (.scale ⟨23, 1999⟩
            (.leaf ⟨32, .length, true, false⟩)
            (.leaf ⟨32, .unshifted, false, false⟩)))
        (.scale ⟨29, 2499⟩
          (.leaf ⟨32, .unshifted, false, false⟩)
          (.scale ⟨233, 19999⟩
            (.leaf ⟨32, .unshifted, false, false⟩)
            (.leaf ⟨30, .half, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk002_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨213, 19999⟩, ⟨117, 9999⟩⟩ claim7Chunk002Tree = true := by decide +kernel

theorem claim7Chunk002 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨213, 19999⟩, ⟨117, 9999⟩⟩ .seven :=
  tree_sound claim7Chunk002_ok

private def claim7Chunk003Tree : Tree :=
  (.scale ⟨49, 3999⟩
    (.scale ⟨239, 19999⟩
      (.scale ⟨59, 4999⟩
        (.scale ⟨47, 3999⟩
          (.leaf ⟨31, .length, true, false⟩)
          (.leaf ⟨31, .length, true, false⟩))
        (.scale ⟨237, 19999⟩
          (.leaf ⟨31, .length, true, false⟩)
          (.scale ⟨119, 9999⟩
            (.leaf ⟨30, .length, true, false⟩)
            (.leaf ⟨31, .unshifted, false, false⟩))))
      (.scale ⟨121, 9999⟩
        (.scale ⟨3, 249⟩
          (.leaf ⟨31, .unshifted, false, false⟩)
          (.scale ⟨241, 19999⟩
            (.leaf ⟨31, .unshifted, false, false⟩)
            (.leaf ⟨30, .length, true, false⟩)))
        (.scale ⟨243, 19999⟩
          (.leaf ⟨30, .length, true, false⟩)
          (.scale ⟨61, 4999⟩
            (.leaf ⟨30, .length, true, false⟩)
            (.leaf ⟨30, .length, true, false⟩)))))
    (.scale ⟨1, 79⟩
      (.scale ⟨247, 19999⟩
        (.scale ⟨123, 9999⟩
          (.leaf ⟨30, .unshifted, false, false⟩)
          (.leaf ⟨30, .unshifted, false, false⟩))
        (.scale ⟨31, 2499⟩
          (.leaf ⟨30, .unshifted, false, false⟩)
          (.scale ⟨249, 19999⟩
            (.leaf ⟨30, .unshifted, false, false⟩)
            (.leaf ⟨29, .length, true, false⟩))))
      (.scale ⟨253, 19999⟩
        (.scale ⟨251, 19999⟩
          (.leaf ⟨29, .length, true, false⟩)
          (.scale ⟨63, 4999⟩
            (.leaf ⟨29, .length, true, false⟩)
            (.leaf ⟨29, .length, true, false⟩)))
        (.scale ⟨127, 9999⟩
          (.leaf ⟨29, .unshifted, false, false⟩)
          (.scale ⟨51, 3999⟩
            (.leaf ⟨29, .unshifted, false, false⟩)
            (.leaf ⟨29, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk003_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨117, 9999⟩, ⟨8, 624⟩⟩ claim7Chunk003Tree = true := by decide +kernel

theorem claim7Chunk003 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨117, 9999⟩, ⟨8, 624⟩⟩ .seven :=
  tree_sound claim7Chunk003_ok

private def claim7Chunk004Tree : Tree :=
  (.scale ⟨133, 9999⟩
    (.scale ⟨261, 19999⟩
      (.scale ⟨129, 9999⟩
        (.scale ⟨257, 19999⟩
          (.leaf ⟨29, .unshifted, false, false⟩)
          (.leaf ⟨28, .length, true, false⟩))
        (.scale ⟨259, 19999⟩
          (.leaf ⟨28, .length, true, false⟩)
          (.scale ⟨13, 999⟩
            (.leaf ⟨28, .length, true, false⟩)
            (.leaf ⟨28, .length, true, false⟩))))
      (.scale ⟨263, 19999⟩
        (.scale ⟨131, 9999⟩
          (.leaf ⟨27, .length, true, false⟩)
          (.leaf ⟨28, .unshifted, false, false⟩))
        (.scale ⟨33, 2499⟩
          (.leaf ⟨28, .unshifted, false, false⟩)
          (.scale ⟨53, 3999⟩
            (.leaf ⟨28, .unshifted, false, false⟩)
            (.leaf ⟨28, .unshifted, false, false⟩)))))
    (.scale ⟨271, 19999⟩
      (.scale ⟨67, 4999⟩
        (.scale ⟨267, 19999⟩
          (.leaf ⟨27, .length, true, false⟩)
          (.leaf ⟨27, .length, true, false⟩))
        (.scale ⟨269, 19999⟩
          (.leaf ⟨27, .length, true, false⟩)
          (.scale ⟨27, 1999⟩
            (.leaf ⟨27, .length, true, false⟩)
            (.leaf ⟨27, .length, true, false⟩))))
      (.scale ⟨137, 9999⟩
        (.scale ⟨17, 1249⟩
          (.leaf ⟨27, .unshifted, false, false⟩)
          (.scale ⟨273, 19999⟩
            (.leaf ⟨27, .unshifted, false, false⟩)
            (.leaf ⟨27, .unshifted, false, false⟩)))
        (.scale ⟨11, 799⟩
          (.leaf ⟨27, .unshifted, false, false⟩)
          (.scale ⟨69, 4999⟩
            (.leaf ⟨27, .unshifted, false, false⟩)
            (.leaf ⟨26, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk004_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨8, 624⟩, ⟨277, 19999⟩⟩ claim7Chunk004Tree = true := by decide +kernel

theorem claim7Chunk004 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨8, 624⟩, ⟨277, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk004_ok

private def claim7Chunk005Tree : Tree :=
  (.scale ⟨9, 624⟩
    (.scale ⟨141, 9999⟩
      (.scale ⟨279, 19999⟩
        (.scale ⟨139, 9999⟩
          (.leaf ⟨26, .length, true, false⟩)
          (.leaf ⟨26, .length, true, false⟩))
        (.scale ⟨7, 499⟩
          (.leaf ⟨26, .length, true, false⟩)
          (.scale ⟨281, 19999⟩
            (.leaf ⟨26, .length, true, false⟩)
            (.leaf ⟨26, .unshifted, false, false⟩))))
      (.scale ⟨57, 3999⟩
        (.scale ⟨283, 19999⟩
          (.leaf ⟨26, .unshifted, false, false⟩)
          (.scale ⟨71, 4999⟩
            (.leaf ⟨26, .unshifted, false, false⟩)
            (.leaf ⟨26, .unshifted, false, false⟩)))
        (.scale ⟨143, 9999⟩
          (.leaf ⟨26, .unshifted, false, false⟩)
          (.scale ⟨287, 19999⟩
            (.leaf ⟨25, .length, true, false⟩)
            (.leaf ⟨25, .length, true, false⟩)))))
    (.scale ⟨293, 19999⟩
      (.scale ⟨29, 1999⟩
        (.scale ⟨289, 19999⟩
          (.leaf ⟨25, .length, true, false⟩)
          (.leaf ⟨25, .length, true, false⟩))
        (.scale ⟨291, 19999⟩
          (.leaf ⟨25, .length, true, false⟩)
          (.scale ⟨73, 4999⟩
            (.leaf ⟨25, .unshifted, false, false⟩)
            (.leaf ⟨25, .unshifted, false, false⟩))))
      (.scale ⟨37, 2499⟩
        (.scale ⟨147, 9999⟩
          (.leaf ⟨25, .unshifted, false, false⟩)
          (.scale ⟨59, 3999⟩
            (.leaf ⟨25, .unshifted, false, false⟩)
            (.leaf ⟨25, .unshifted, false, false⟩)))
        (.scale ⟨297, 19999⟩
          (.leaf ⟨25, .unshifted, false, false⟩)
          (.scale ⟨149, 9999⟩
            (.leaf ⟨25, .unshifted, false, false⟩)
            (.leaf ⟨24, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk005_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨277, 19999⟩, ⟨299, 19999⟩⟩ claim7Chunk005Tree = true := by decide +kernel

theorem claim7Chunk005 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨277, 19999⟩, ⟨299, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk005_ok

end Erdos361.Certificates.Row23Windows
