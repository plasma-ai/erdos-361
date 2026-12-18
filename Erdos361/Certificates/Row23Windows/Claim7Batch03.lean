module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.seven` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim7Chunk018Tree : Tree :=
  (.scale ⟨567, 19999⟩
    (.scale ⟨281, 9999⟩
      (.scale ⟨559, 19999⟩
        (.scale ⟨279, 9999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.leaf ⟨13, .unshifted, false, false⟩))
        (.scale ⟨7, 249⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨561, 19999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, true⟩))))
      (.scale ⟨141, 4999⟩
        (.scale ⟨563, 19999⟩
          (.leaf ⟨12, .length, true, false⟩)
          (.leaf ⟨12, .length, true, false⟩))
        (.scale ⟨113, 3999⟩
          (.leaf ⟨12, .length, true, false⟩)
          (.scale ⟨283, 9999⟩
            (.leaf ⟨12, .length, true, false⟩)
            (.leaf ⟨12, .length, true, false⟩)))))
    (.scale ⟨143, 4999⟩
      (.scale ⟨569, 19999⟩
        (.scale ⟨71, 2499⟩
          (.leaf ⟨12, .length, true, false⟩)
          (.leaf ⟨12, .length, true, false⟩))
        (.scale ⟨57, 1999⟩
          (.leaf ⟨12, .length, true, false⟩)
          (.scale ⟨571, 19999⟩
            (.leaf ⟨12, .length, true, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩))))
      (.scale ⟨23, 799⟩
        (.scale ⟨573, 19999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨287, 9999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩)))
        (.scale ⟨18, 624⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨577, 19999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk018_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨557, 19999⟩, ⟨289, 9999⟩⟩ claim7Chunk018Tree = true := by decide +kernel

theorem claim7Chunk018 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨557, 19999⟩, ⟨289, 9999⟩⟩ .seven :=
  tree_sound claim7Chunk018_ok

private def claim7Chunk019Tree : Tree :=
  (.scale ⟨589, 19999⟩
    (.scale ⟨583, 19999⟩
      (.scale ⟨29, 999⟩
        (.scale ⟨579, 19999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.leaf ⟨12, .unshifted, false, false⟩))
        (.scale ⟨581, 19999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨291, 9999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩))))
      (.scale ⟨293, 9999⟩
        (.scale ⟨73, 2499⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨117, 3999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩)))
        (.scale ⟨587, 19999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨147, 4999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩)))))
    (.scale ⟨297, 9999⟩
      (.scale ⟨591, 19999⟩
        (.scale ⟨59, 1999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.leaf ⟨12, .unshifted, false, false⟩))
        (.scale ⟨37, 1249⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨593, 19999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩))))
      (.scale ⟨597, 19999⟩
        (.scale ⟨119, 3999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨149, 4999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩)))
        (.scale ⟨299, 9999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨599, 19999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk019_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨289, 9999⟩, ⟨3, 99⟩⟩ claim7Chunk019Tree = true := by decide +kernel

theorem claim7Chunk019 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨289, 9999⟩, ⟨3, 99⟩⟩ .seven :=
  tree_sound claim7Chunk019_ok

private def claim7Chunk020Tree : Tree :=
  (.scale ⟨61, 1999⟩
    (.scale ⟨121, 3999⟩
      (.scale ⟨301, 9999⟩
        (.scale ⟨601, 19999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.leaf ⟨12, .unshifted, false, false⟩))
        (.scale ⟨603, 19999⟩
          (.leaf ⟨12, .unshifted, false, false⟩)
          (.scale ⟨151, 4999⟩
            (.leaf ⟨12, .unshifted, false, false⟩)
            (.leaf ⟨12, .unshifted, false, false⟩))))
      (.scale ⟨607, 19999⟩
        (.scale ⟨303, 9999⟩
          (.leaf ⟨12, .unshifted, false, true⟩)
          (.leaf ⟨12, .unshifted, false, true⟩))
        (.scale ⟨19, 624⟩
          (.leaf ⟨11, .length, true, false⟩)
          (.scale ⟨609, 19999⟩
            (.leaf ⟨11, .length, true, false⟩)
            (.leaf ⟨11, .length, true, false⟩)))))
    (.scale ⟨123, 3999⟩
      (.scale ⟨153, 4999⟩
        (.scale ⟨611, 19999⟩
          (.leaf ⟨11, .length, true, false⟩)
          (.leaf ⟨11, .length, true, false⟩))
        (.scale ⟨613, 19999⟩
          (.leaf ⟨11, .length, true, false⟩)
          (.scale ⟨307, 9999⟩
            (.leaf ⟨11, .length, true, false⟩)
            (.leaf ⟨11, .length, true, false⟩))))
      (.scale ⟨309, 9999⟩
        (.scale ⟨77, 2499⟩
          (.leaf ⟨11, .length, true, false⟩)
          (.scale ⟨617, 19999⟩
            (.leaf ⟨11, .length, true, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩)))
        (.scale ⟨619, 19999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨31, 999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk020_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 99⟩, ⟨621, 19999⟩⟩ claim7Chunk020Tree = true := by decide +kernel

theorem claim7Chunk020 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 99⟩, ⟨621, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk020_ok

private def claim7Chunk021Tree : Tree :=
  (.scale ⟨79, 2499⟩
    (.scale ⟨313, 9999⟩
      (.scale ⟨623, 19999⟩
        (.scale ⟨311, 9999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.leaf ⟨11, .unshifted, false, false⟩))
        (.scale ⟨39, 1249⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨1, 31⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩))))
      (.scale ⟨629, 19999⟩
        (.scale ⟨627, 19999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨157, 4999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩)))
        (.scale ⟨63, 1999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨631, 19999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩)))))
    (.scale ⟨637, 19999⟩
      (.scale ⟨317, 9999⟩
        (.scale ⟨633, 19999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.leaf ⟨11, .unshifted, false, false⟩))
        (.scale ⟨127, 3999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨159, 4999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩))))
      (.scale ⟨4, 124⟩
        (.scale ⟨319, 9999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨639, 19999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩)))
        (.scale ⟨641, 19999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨321, 9999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk021_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨621, 19999⟩, ⟨643, 19999⟩⟩ claim7Chunk021Tree = true := by decide +kernel

theorem claim7Chunk021 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨621, 19999⟩, ⟨643, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk021_ok

private def claim7Chunk022Tree : Tree :=
  (.scale ⟨653, 19999⟩
    (.scale ⟨81, 2499⟩
      (.scale ⟨129, 3999⟩
        (.scale ⟨161, 4999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.leaf ⟨11, .unshifted, false, false⟩))
        (.scale ⟨323, 9999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨647, 19999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩))))
      (.scale ⟨13, 399⟩
        (.scale ⟨649, 19999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.leaf ⟨11, .unshifted, false, false⟩))
        (.scale ⟨651, 19999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.scale ⟨163, 4999⟩
            (.leaf ⟨11, .unshifted, false, false⟩)
            (.leaf ⟨11, .unshifted, false, false⟩)))))
    (.scale ⟨329, 9999⟩
      (.scale ⟨131, 3999⟩
        (.scale ⟨327, 9999⟩
          (.leaf ⟨11, .unshifted, false, false⟩)
          (.leaf ⟨11, .unshifted, false, false⟩))
        (.scale ⟨41, 1249⟩
          (.leaf ⟨11, .unshifted, false, true⟩)
          (.scale ⟨657, 19999⟩
            (.leaf ⟨11, .unshifted, false, true⟩)
            (.leaf ⟨11, .unshifted, false, true⟩))))
      (.scale ⟨661, 19999⟩
        (.scale ⟨659, 19999⟩
          (.leaf ⟨11, .unshifted, false, true⟩)
          (.scale ⟨33, 999⟩
            (.leaf ⟨11, .unshifted, false, true⟩)
            (.leaf ⟨10, .length, true, false⟩)))
        (.scale ⟨331, 9999⟩
          (.leaf ⟨10, .length, true, false⟩)
          (.scale ⟨663, 19999⟩
            (.leaf ⟨10, .length, true, false⟩)
            (.leaf ⟨10, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk022_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨643, 19999⟩, ⟨83, 2499⟩⟩ claim7Chunk022Tree = true := by decide +kernel

theorem claim7Chunk022 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨643, 19999⟩, ⟨83, 2499⟩⟩ .seven :=
  tree_sound claim7Chunk022_ok

private def claim7Chunk023Tree : Tree :=
  (.scale ⟨27, 799⟩
    (.scale ⟨669, 19999⟩
      (.scale ⟨333, 9999⟩
        (.scale ⟨133, 3999⟩
          (.leaf ⟨10, .length, true, false⟩)
          (.leaf ⟨10, .length, true, false⟩))
        (.scale ⟨667, 19999⟩
          (.leaf ⟨10, .length, true, false⟩)
          (.scale ⟨167, 4999⟩
            (.leaf ⟨10, .length, true, false⟩)
            (.leaf ⟨10, .length, true, false⟩))))
      (.scale ⟨21, 624⟩
        (.scale ⟨67, 1999⟩
          (.leaf ⟨10, .length, true, false⟩)
          (.scale ⟨671, 19999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩)))
        (.scale ⟨673, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨337, 9999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩)))))
    (.scale ⟨17, 499⟩
      (.scale ⟨677, 19999⟩
        (.scale ⟨169, 4999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.leaf ⟨10, .unshifted, false, false⟩))
        (.scale ⟨339, 9999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨679, 19999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩))))
      (.scale ⟨683, 19999⟩
        (.scale ⟨681, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨341, 9999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩)))
        (.scale ⟨171, 4999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨137, 3999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk023_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 2499⟩, ⟨343, 9999⟩⟩ claim7Chunk023Tree = true := by decide +kernel

theorem claim7Chunk023 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 2499⟩, ⟨343, 9999⟩⟩ .seven :=
  tree_sound claim7Chunk023_ok

end Erdos361.Certificates.Row23Windows
