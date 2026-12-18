module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.seven` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim7Chunk006Tree : Tree :=
  (.scale ⟨309, 19999⟩
    (.scale ⟨19, 1249⟩
      (.scale ⟨301, 19999⟩
        (.scale ⟨3, 199⟩
          (.leaf ⟨24, .length, true, false⟩)
          (.leaf ⟨24, .length, true, false⟩))
        (.scale ⟨151, 9999⟩
          (.leaf ⟨24, .length, true, false⟩)
          (.scale ⟨303, 19999⟩
            (.leaf ⟨24, .length, true, false⟩)
            (.leaf ⟨24, .unshifted, false, false⟩))))
      (.scale ⟨153, 9999⟩
        (.scale ⟨61, 3999⟩
          (.leaf ⟨24, .unshifted, false, false⟩)
          (.leaf ⟨24, .unshifted, false, false⟩))
        (.scale ⟨307, 19999⟩
          (.leaf ⟨24, .unshifted, false, false⟩)
          (.scale ⟨77, 4999⟩
            (.leaf ⟨24, .unshifted, false, false⟩)
            (.leaf ⟨24, .unshifted, false, false⟩)))))
    (.scale ⟨157, 9999⟩
      (.scale ⟨311, 19999⟩
        (.scale ⟨31, 1999⟩
          (.leaf ⟨24, .unshifted, false, false⟩)
          (.leaf ⟨23, .length, true, false⟩))
        (.scale ⟨39, 2499⟩
          (.leaf ⟨23, .length, true, false⟩)
          (.scale ⟨313, 19999⟩
            (.leaf ⟨23, .length, true, false⟩)
            (.leaf ⟨23, .length, true, false⟩))))
      (.scale ⟨317, 19999⟩
        (.scale ⟨63, 3999⟩
          (.leaf ⟨23, .length, true, false⟩)
          (.scale ⟨79, 4999⟩
            (.leaf ⟨23, .unshifted, false, false⟩)
            (.leaf ⟨23, .unshifted, false, false⟩)))
        (.scale ⟨159, 9999⟩
          (.leaf ⟨23, .unshifted, false, false⟩)
          (.scale ⟨319, 19999⟩
            (.leaf ⟨23, .unshifted, false, false⟩)
            (.leaf ⟨23, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk006_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨299, 19999⟩, ⟨2, 124⟩⟩ claim7Chunk006Tree = true := by decide +kernel

theorem claim7Chunk006 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨299, 19999⟩, ⟨2, 124⟩⟩ .seven :=
  tree_sound claim7Chunk006_ok

private def claim7Chunk007Tree : Tree :=
  (.scale ⟨331, 19999⟩
    (.scale ⟨13, 799⟩
      (.scale ⟨161, 9999⟩
        (.scale ⟨321, 19999⟩
          (.leaf ⟨23, .unshifted, false, false⟩)
          (.leaf ⟨23, .unshifted, false, false⟩))
        (.scale ⟨323, 19999⟩
          (.leaf ⟨23, .unshifted, false, false⟩)
          (.scale ⟨81, 4999⟩
            (.leaf ⟨22, .length, true, false⟩)
            (.leaf ⟨22, .length, true, false⟩))))
      (.scale ⟨41, 2499⟩
        (.scale ⟨163, 9999⟩
          (.leaf ⟨22, .length, true, false⟩)
          (.scale ⟨327, 19999⟩
            (.leaf ⟨22, .length, true, false⟩)
            (.leaf ⟨22, .length, true, false⟩)))
        (.scale ⟨329, 19999⟩
          (.leaf ⟨22, .unshifted, false, false⟩)
          (.scale ⟨33, 1999⟩
            (.leaf ⟨22, .unshifted, false, false⟩)
            (.leaf ⟨22, .unshifted, false, false⟩)))))
    (.scale ⟨21, 1249⟩
      (.scale ⟨333, 19999⟩
        (.scale ⟨83, 4999⟩
          (.leaf ⟨22, .unshifted, false, false⟩)
          (.leaf ⟨22, .unshifted, false, false⟩))
        (.scale ⟨167, 9999⟩
          (.leaf ⟨22, .unshifted, false, false⟩)
          (.scale ⟨67, 3999⟩
            (.leaf ⟨22, .unshifted, false, false⟩)
            (.leaf ⟨22, .unshifted, false, false⟩))))
      (.scale ⟨339, 19999⟩
        (.scale ⟨337, 19999⟩
          (.leaf ⟨22, .unshifted, false, false⟩)
          (.scale ⟨169, 9999⟩
            (.leaf ⟨21, .length, true, false⟩)
            (.leaf ⟨21, .length, true, false⟩)))
        (.scale ⟨17, 999⟩
          (.leaf ⟨21, .length, true, false⟩)
          (.scale ⟨341, 19999⟩
            (.leaf ⟨21, .length, true, false⟩)
            (.leaf ⟨21, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk007_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨2, 124⟩, ⟨171, 9999⟩⟩ claim7Chunk007Tree = true := by decide +kernel

theorem claim7Chunk007 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨2, 124⟩, ⟨171, 9999⟩⟩ .seven :=
  tree_sound claim7Chunk007_ok

private def claim7Chunk008Tree : Tree :=
  (.scale ⟨11, 624⟩
    (.scale ⟨347, 19999⟩
      (.scale ⟨43, 2499⟩
        (.scale ⟨343, 19999⟩
          (.leaf ⟨21, .length, true, false⟩)
          (.leaf ⟨21, .unshifted, false, false⟩))
        (.scale ⟨69, 3999⟩
          (.leaf ⟨21, .unshifted, false, false⟩)
          (.scale ⟨173, 9999⟩
            (.leaf ⟨21, .unshifted, false, false⟩)
            (.leaf ⟨21, .unshifted, false, false⟩))))
      (.scale ⟨349, 19999⟩
        (.scale ⟨87, 4999⟩
          (.leaf ⟨21, .unshifted, false, false⟩)
          (.leaf ⟨21, .unshifted, false, false⟩))
        (.scale ⟨7, 399⟩
          (.leaf ⟨21, .unshifted, false, false⟩)
          (.scale ⟨351, 19999⟩
            (.leaf ⟨21, .unshifted, false, false⟩)
            (.leaf ⟨21, .unshifted, false, false⟩)))))
    (.scale ⟨357, 19999⟩
      (.scale ⟨177, 9999⟩
        (.scale ⟨353, 19999⟩
          (.leaf ⟨21, .unshifted, false, false⟩)
          (.leaf ⟨20, .length, true, false⟩))
        (.scale ⟨71, 3999⟩
          (.leaf ⟨20, .length, true, false⟩)
          (.scale ⟨89, 4999⟩
            (.leaf ⟨20, .length, true, false⟩)
            (.leaf ⟨20, .length, true, false⟩))))
      (.scale ⟨9, 499⟩
        (.scale ⟨179, 9999⟩
          (.leaf ⟨20, .length, true, false⟩)
          (.scale ⟨359, 19999⟩
            (.leaf ⟨20, .length, true, false⟩)
            (.leaf ⟨20, .unshifted, false, false⟩)))
        (.scale ⟨361, 19999⟩
          (.leaf ⟨20, .unshifted, false, false⟩)
          (.scale ⟨181, 9999⟩
            (.leaf ⟨20, .unshifted, false, false⟩)
            (.leaf ⟨20, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk008_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨171, 9999⟩, ⟨363, 19999⟩⟩ claim7Chunk008Tree = true := by decide +kernel

theorem claim7Chunk008 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨171, 9999⟩, ⟨363, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk008_ok

private def claim7Chunk009Tree : Tree :=
  (.scale ⟨187, 9999⟩
    (.scale ⟨23, 1249⟩
      (.scale ⟨73, 3999⟩
        (.scale ⟨91, 4999⟩
          (.leaf ⟨20, .unshifted, false, false⟩)
          (.leaf ⟨20, .unshifted, false, false⟩))
        (.scale ⟨183, 9999⟩
          (.leaf ⟨20, .unshifted, false, false⟩)
          (.scale ⟨367, 19999⟩
            (.leaf ⟨20, .unshifted, false, false⟩)
            (.leaf ⟨20, .unshifted, false, false⟩))))
      (.scale ⟨371, 19999⟩
        (.scale ⟨369, 19999⟩
          (.leaf ⟨20, .unshifted, false, false⟩)
          (.scale ⟨37, 1999⟩
            (.leaf ⟨20, .unshifted, false, false⟩)
            (.leaf ⟨19, .length, true, false⟩)))
        (.scale ⟨93, 4999⟩
          (.leaf ⟨19, .length, true, false⟩)
          (.scale ⟨373, 19999⟩
            (.leaf ⟨19, .length, true, false⟩)
            (.leaf ⟨19, .length, true, false⟩)))))
    (.scale ⟨379, 19999⟩
      (.scale ⟨47, 2499⟩
        (.scale ⟨3, 159⟩
          (.leaf ⟨19, .length, true, false⟩)
          (.leaf ⟨19, .length, true, false⟩))
        (.scale ⟨377, 19999⟩
          (.leaf ⟨19, .unshifted, false, false⟩)
          (.scale ⟨189, 9999⟩
            (.leaf ⟨19, .unshifted, false, false⟩)
            (.leaf ⟨19, .unshifted, false, false⟩))))
      (.scale ⟨191, 9999⟩
        (.scale ⟨19, 999⟩
          (.leaf ⟨19, .unshifted, false, false⟩)
          (.scale ⟨381, 19999⟩
            (.leaf ⟨19, .unshifted, false, false⟩)
            (.leaf ⟨19, .unshifted, false, false⟩)))
        (.scale ⟨383, 19999⟩
          (.leaf ⟨19, .unshifted, false, false⟩)
          (.scale ⟨12, 624⟩
            (.leaf ⟨19, .unshifted, false, false⟩)
            (.leaf ⟨19, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk009_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨363, 19999⟩, ⟨77, 3999⟩⟩ claim7Chunk009Tree = true := by decide +kernel

theorem claim7Chunk009 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨363, 19999⟩, ⟨77, 3999⟩⟩ .seven :=
  tree_sound claim7Chunk009_ok

private def claim7Chunk010Tree : Tree :=
  (.scale ⟨79, 3999⟩
    (.scale ⟨39, 1999⟩
      (.scale ⟨387, 19999⟩
        (.scale ⟨193, 9999⟩
          (.leaf ⟨19, .unshifted, false, false⟩)
          (.leaf ⟨19, .unshifted, false, false⟩))
        (.scale ⟨97, 4999⟩
          (.leaf ⟨19, .unshifted, false, false⟩)
          (.scale ⟨389, 19999⟩
            (.leaf ⟨19, .unshifted, false, false⟩)
            (.leaf ⟨18, .length, true, false⟩))))
      (.scale ⟨49, 2499⟩
        (.scale ⟨391, 19999⟩
          (.leaf ⟨18, .length, true, false⟩)
          (.leaf ⟨18, .length, true, false⟩))
        (.scale ⟨393, 19999⟩
          (.leaf ⟨18, .length, true, false⟩)
          (.scale ⟨197, 9999⟩
            (.leaf ⟨18, .length, true, false⟩)
            (.leaf ⟨18, .length, true, false⟩)))))
    (.scale ⟨1, 49⟩
      (.scale ⟨397, 19999⟩
        (.scale ⟨99, 4999⟩
          (.leaf ⟨18, .length, true, false⟩)
          (.leaf ⟨18, .unshifted, false, false⟩))
        (.scale ⟨199, 9999⟩
          (.leaf ⟨18, .unshifted, false, false⟩)
          (.scale ⟨399, 19999⟩
            (.leaf ⟨18, .unshifted, false, false⟩)
            (.leaf ⟨18, .unshifted, false, false⟩))))
      (.scale ⟨403, 19999⟩
        (.scale ⟨401, 19999⟩
          (.leaf ⟨18, .unshifted, false, false⟩)
          (.scale ⟨201, 9999⟩
            (.leaf ⟨18, .unshifted, false, false⟩)
            (.leaf ⟨18, .unshifted, false, false⟩)))
        (.scale ⟨101, 4999⟩
          (.leaf ⟨18, .unshifted, false, false⟩)
          (.scale ⟨81, 3999⟩
            (.leaf ⟨18, .unshifted, false, false⟩)
            (.leaf ⟨18, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk010_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨77, 3999⟩, ⟨203, 9999⟩⟩ claim7Chunk010Tree = true := by decide +kernel

theorem claim7Chunk010 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨77, 3999⟩, ⟨203, 9999⟩⟩ .seven :=
  tree_sound claim7Chunk010_ok

private def claim7Chunk011Tree : Tree :=
  (.scale ⟨417, 19999⟩
    (.scale ⟨411, 19999⟩
      (.scale ⟨51, 2499⟩
        (.scale ⟨407, 19999⟩
          (.leaf ⟨18, .unshifted, false, false⟩)
          (.leaf ⟨18, .unshifted, false, false⟩))
        (.scale ⟨409, 19999⟩
          (.leaf ⟨18, .unshifted, false, false⟩)
          (.scale ⟨41, 1999⟩
            (.leaf ⟨18, .unshifted, false, false⟩)
            (.leaf ⟨17, .length, true, false⟩))))
      (.scale ⟨207, 9999⟩
        (.scale ⟨103, 4999⟩
          (.leaf ⟨17, .length, true, false⟩)
          (.scale ⟨413, 19999⟩
            (.leaf ⟨17, .length, true, false⟩)
            (.leaf ⟨17, .length, true, false⟩)))
        (.scale ⟨83, 3999⟩
          (.leaf ⟨17, .length, true, false⟩)
          (.scale ⟨13, 624⟩
            (.leaf ⟨17, .length, true, false⟩)
            (.leaf ⟨17, .length, true, false⟩)))))
    (.scale ⟨211, 9999⟩
      (.scale ⟨419, 19999⟩
        (.scale ⟨209, 9999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.leaf ⟨17, .unshifted, false, false⟩))
        (.scale ⟨21, 999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.scale ⟨421, 19999⟩
            (.leaf ⟨17, .unshifted, false, false⟩)
            (.leaf ⟨17, .unshifted, false, false⟩))))
      (.scale ⟨17, 799⟩
        (.scale ⟨423, 19999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.scale ⟨53, 2499⟩
            (.leaf ⟨17, .unshifted, false, false⟩)
            (.leaf ⟨17, .unshifted, false, false⟩)))
        (.scale ⟨213, 9999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.scale ⟨427, 19999⟩
            (.leaf ⟨17, .unshifted, false, false⟩)
            (.leaf ⟨17, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk011_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨203, 9999⟩, ⟨107, 4999⟩⟩ claim7Chunk011Tree = true := by decide +kernel

theorem claim7Chunk011 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨203, 9999⟩, ⟨107, 4999⟩⟩ .seven :=
  tree_sound claim7Chunk011_ok

end Erdos361.Certificates.Row23Windows
