module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk000Tree : Tree :=
  (.scale ⟨53, 19999⟩
    (.scale ⟨51, 19999⟩
      (.scale ⟨101, 39999⟩
        (.leaf ⟨136, .length, false, false⟩)
        (.scale ⟨203, 79999⟩
          (.leaf ⟨135, .length, false, false⟩)
          (.leaf ⟨134, .length, false, false⟩)))
      (.scale ⟨13, 4999⟩
        (.scale ⟨103, 39999⟩
          (.scale ⟨41, 15999⟩
            (.leaf ⟨134, .length, false, false⟩)
            (.leaf ⟨133, .length, false, false⟩))
          (.leaf ⟨132, .length, false, false⟩))
        (.scale ⟨21, 7999⟩
          (.leaf ⟨131, .length, false, false⟩)
          (.scale ⟨211, 79999⟩
            (.leaf ⟨130, .length, false, false⟩)
            (.leaf ⟨129, .length, false, false⟩)))))
    (.scale ⟨11, 3999⟩
      (.scale ⟨27, 9999⟩
        (.scale ⟨107, 39999⟩
          (.scale ⟨213, 79999⟩
            (.leaf ⟨129, .length, false, false⟩)
            (.leaf ⟨128, .length, false, false⟩))
          (.leaf ⟨127, .length, false, false⟩))
        (.scale ⟨109, 39999⟩
          (.leaf ⟨126, .length, false, false⟩)
          (.leaf ⟨125, .length, false, false⟩)))
      (.scale ⟨7, 2499⟩
        (.scale ⟨111, 39999⟩
          (.leaf ⟨124, .length, false, false⟩)
          (.scale ⟨223, 79999⟩
            (.leaf ⟨123, .length, false, false⟩)
            (.leaf ⟨122, .length, false, false⟩)))
        (.scale ⟨113, 39999⟩
          (.scale ⟨9, 3199⟩
            (.leaf ⟨122, .length, false, false⟩)
            (.leaf ⟨121, .length, false, false⟩))
          (.scale ⟨227, 79999⟩
            (.leaf ⟨121, .length, false, false⟩)
            (.leaf ⟨120, .length, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk000_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨57, 19999⟩⟩ claim5Chunk000Tree = true := by decide +kernel

theorem claim5Chunk000 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 399⟩, ⟨57, 19999⟩⟩ .five :=
  tree_sound claim5Chunk000_ok

private def claim5Chunk001Tree : Tree :=
  (.scale ⟨61, 19999⟩
    (.scale ⟨59, 19999⟩
      (.scale ⟨29, 9999⟩
        (.scale ⟨23, 7999⟩
          (.scale ⟨229, 79999⟩
            (.leaf ⟨120, .length, false, false⟩)
            (.leaf ⟨119, .length, false, false⟩))
          (.scale ⟨231, 79999⟩
            (.leaf ⟨119, .length, false, false⟩)
            (.leaf ⟨118, .length, false, false⟩)))
        (.scale ⟨117, 39999⟩
          (.scale ⟨233, 79999⟩
            (.leaf ⟨118, .length, false, false⟩)
            (.leaf ⟨117, .length, false, false⟩))
          (.scale ⟨47, 15999⟩
            (.leaf ⟨117, .length, false, false⟩)
            (.leaf ⟨116, .length, false, false⟩))))
      (.scale ⟨3, 999⟩
        (.scale ⟨119, 39999⟩
          (.scale ⟨237, 79999⟩
            (.leaf ⟨116, .length, false, false⟩)
            (.leaf ⟨115, .length, false, false⟩))
          (.scale ⟨239, 79999⟩
            (.leaf ⟨115, .length, false, false⟩)
            (.leaf ⟨114, .length, false, false⟩)))
        (.scale ⟨121, 39999⟩
          (.scale ⟨241, 79999⟩
            (.leaf ⟨114, .length, false, false⟩)
            (.leaf ⟨113, .length, false, false⟩))
          (.scale ⟨243, 79999⟩
            (.leaf ⟨113, .length, false, false⟩)
            (.leaf ⟨112, .length, false, false⟩)))))
    (.scale ⟨63, 19999⟩
      (.scale ⟨31, 9999⟩
        (.scale ⟨123, 39999⟩
          (.scale ⟨49, 15999⟩
            (.leaf ⟨112, .length, false, false⟩)
            (.leaf ⟨111, .length, false, false⟩))
          (.scale ⟨247, 79999⟩
            (.leaf ⟨111, .length, false, false⟩)
            (.leaf ⟨110, .length, false, false⟩)))
        (.scale ⟨1, 319⟩
          (.leaf ⟨110, .length, false, false⟩)
          (.leaf ⟨109, .length, false, false⟩)))
      (.scale ⟨2, 624⟩
        (.scale ⟨127, 39999⟩
          (.leaf ⟨108, .length, false, false⟩)
          (.leaf ⟨107, .length, false, false⟩))
        (.scale ⟨129, 39999⟩
          (.scale ⟨257, 79999⟩
            (.leaf ⟨107, .length, false, false⟩)
            (.leaf ⟨106, .length, false, false⟩))
          (.scale ⟨259, 79999⟩
            (.leaf ⟨106, .length, false, false⟩)
            (.leaf ⟨105, .length, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk001_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨57, 19999⟩, ⟨13, 3999⟩⟩ claim5Chunk001Tree = true := by decide +kernel

theorem claim5Chunk001 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨57, 19999⟩, ⟨13, 3999⟩⟩ .five :=
  tree_sound claim5Chunk001_ok

private def claim5Chunk002Tree : Tree :=
  (.scale ⟨17, 4999⟩
    (.scale ⟨33, 9999⟩
      (.scale ⟨131, 39999⟩
        (.leaf ⟨105, .length, false, false⟩)
        (.leaf ⟨104, .length, false, false⟩))
      (.scale ⟨67, 19999⟩
        (.scale ⟨133, 39999⟩
          (.leaf ⟨103, .length, false, false⟩)
          (.scale ⟨267, 79999⟩
            (.leaf ⟨103, .length, false, false⟩)
            (.leaf ⟨102, .length, false, false⟩)))
        (.scale ⟨27, 7999⟩
          (.scale ⟨269, 79999⟩
            (.leaf ⟨102, .length, false, false⟩)
            (.leaf ⟨101, .length, false, false⟩))
          (.leaf ⟨101, .length, false, false⟩))))
    (.scale ⟨7, 1999⟩
      (.scale ⟨69, 19999⟩
        (.scale ⟨137, 39999⟩
          (.leaf ⟨100, .length, false, false⟩)
          (.scale ⟨11, 3199⟩
            (.leaf ⟨100, .length, false, false⟩)
            (.leaf ⟨99, .length, false, false⟩)))
        (.scale ⟨139, 39999⟩
          (.scale ⟨277, 79999⟩
            (.leaf ⟨99, .length, false, false⟩)
            (.leaf ⟨98, .length, false, false⟩))
          (.leaf ⟨98, .length, false, false⟩)))
      (.scale ⟨71, 19999⟩
        (.scale ⟨141, 39999⟩
          (.leaf ⟨97, .length, false, false⟩)
          (.scale ⟨283, 79999⟩
            (.leaf ⟨97, .length, false, false⟩)
            (.leaf ⟨96, .length, false, false⟩)))
        (.scale ⟨143, 39999⟩
          (.leaf ⟨96, .length, false, false⟩)
          (.leaf ⟨95, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk002_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 3999⟩, ⟨9, 2499⟩⟩ claim5Chunk002Tree = true := by decide +kernel

theorem claim5Chunk002 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 3999⟩, ⟨9, 2499⟩⟩ .five :=
  tree_sound claim5Chunk002_ok

private def claim5Chunk003Tree : Tree :=
  (.scale ⟨37, 9999⟩
    (.scale ⟨73, 19999⟩
      (.scale ⟨29, 7999⟩
        (.scale ⟨289, 79999⟩
          (.leaf ⟨95, .length, false, false⟩)
          (.leaf ⟨94, .length, false, false⟩))
        (.leaf ⟨94, .length, false, false⟩))
      (.scale ⟨147, 39999⟩
        (.leaf ⟨93, .length, false, false⟩)
        (.scale ⟨59, 15999⟩
          (.leaf ⟨93, .length, false, false⟩)
          (.scale ⟨591, 159999⟩
            (.leaf ⟨93, .length, false, false⟩)
            (.leaf ⟨92, .length, false, false⟩)))))
    (.scale ⟨3, 799⟩
      (.scale ⟨149, 39999⟩
        (.leaf ⟨92, .length, false, false⟩)
        (.scale ⟨299, 79999⟩
          (.scale ⟨597, 159999⟩
            (.leaf ⟨92, .length, false, false⟩)
            (.leaf ⟨91, .length, false, false⟩))
          (.leaf ⟨91, .length, false, false⟩)))
      (.scale ⟨151, 39999⟩
        (.scale ⟨301, 79999⟩
          (.leaf ⟨91, .length, false, false⟩)
          (.scale ⟨603, 159999⟩
            (.leaf ⟨91, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨90, .length, false, false⟩)
              (.leaf ⟨91, .length, false, false⟩))))
        (.leaf ⟨90, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk003_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨9, 2499⟩, ⟨19, 4999⟩⟩ claim5Chunk003Tree = true := by decide +kernel

theorem claim5Chunk003 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨9, 2499⟩, ⟨19, 4999⟩⟩ .five :=
  tree_sound claim5Chunk003_ok

private def claim5Chunk004Tree : Tree :=
  (.scale ⟨39, 9999⟩
    (.scale ⟨77, 19999⟩
      (.scale ⟨153, 39999⟩
        (.scale ⟨61, 15999⟩
          (.leaf ⟨90, .length, false, false⟩)
          (.leaf ⟨89, .length, false, false⟩))
        (.leaf ⟨89, .length, false, false⟩))
      (.scale ⟨31, 7999⟩
        (.scale ⟨309, 79999⟩
          (.scale ⟨617, 159999⟩
            (.leaf ⟨89, .length, false, false⟩)
            (.leaf ⟨88, .length, false, false⟩))
          (.leaf ⟨88, .length, false, false⟩))
        (.leaf ⟨88, .length, false, false⟩)))
    (.scale ⟨79, 19999⟩
      (.scale ⟨157, 39999⟩
        (.leaf ⟨87, .length, false, false⟩)
        (.scale ⟨63, 15999⟩
          (.leaf ⟨87, .length, false, false⟩)
          (.scale ⟨631, 159999⟩
            (.leaf ⟨87, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨86, .length, false, false⟩)
              (.leaf ⟨87, .length, false, false⟩)))))
      (.scale ⟨159, 39999⟩
        (.leaf ⟨86, .length, false, false⟩)
        (.scale ⟨319, 79999⟩
          (.leaf ⟨86, .length, false, false⟩)
          (.scale ⟨639, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨85, .length, false, false⟩)
              (.leaf ⟨86, .length, false, false⟩))
            (.leaf ⟨85, .length, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk004_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 4999⟩, ⟨1, 249⟩⟩ claim5Chunk004Tree = true := by decide +kernel

theorem claim5Chunk004 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 4999⟩, ⟨1, 249⟩⟩ .five :=
  tree_sound claim5Chunk004_ok

private def claim5Chunk005Tree : Tree :=
  (.scale ⟨81, 19999⟩
    (.scale ⟨161, 39999⟩
      (.leaf ⟨85, .length, false, false⟩)
      (.scale ⟨323, 79999⟩
        (.leaf ⟨85, .length, false, false⟩)
        (.scale ⟨647, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨84, .length, false, false⟩)
            (.leaf ⟨85, .length, false, false⟩))
          (.leaf ⟨84, .length, false, false⟩))))
    (.scale ⟨41, 9999⟩
      (.scale ⟨163, 39999⟩
        (.leaf ⟨84, .length, false, false⟩)
        (.scale ⟨327, 79999⟩
          (.scale ⟨653, 159999⟩
            (.leaf ⟨84, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨83, .length, false, false⟩)
              (.leaf ⟨84, .length, false, false⟩)))
          (.leaf ⟨83, .length, false, false⟩)))
      (.scale ⟨33, 7999⟩
        (.leaf ⟨83, .length, false, false⟩)
        (.scale ⟨331, 79999⟩
          (.scale ⟨661, 159999⟩
            (.leaf ⟨83, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨82, .length, false, false⟩)
              (.leaf ⟨83, .length, false, false⟩)))
          (.leaf ⟨82, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk005_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 249⟩, ⟨83, 19999⟩⟩ claim5Chunk005Tree = true := by decide +kernel

theorem claim5Chunk005 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 249⟩, ⟨83, 19999⟩⟩ .five :=
  tree_sound claim5Chunk005_ok

end Erdos361.Certificates.Row23Windows
