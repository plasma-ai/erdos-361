module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.seven` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim7Chunk024Tree : Tree :=
  (.scale ⟨87, 2499⟩
    (.scale ⟨691, 19999⟩
      (.scale ⟨43, 1249⟩
        (.scale ⟨687, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.leaf ⟨10, .unshifted, false, false⟩))
        (.scale ⟨689, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨69, 1999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩))))
      (.scale ⟨693, 19999⟩
        (.scale ⟨173, 4999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.leaf ⟨10, .unshifted, false, false⟩))
        (.scale ⟨347, 9999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨139, 3999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩)))))
    (.scale ⟨701, 19999⟩
      (.scale ⟨349, 9999⟩
        (.scale ⟨697, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.leaf ⟨10, .unshifted, false, false⟩))
        (.scale ⟨699, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨7, 199⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩))))
      (.scale ⟨22, 624⟩
        (.scale ⟨351, 9999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨703, 19999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩)))
        (.scale ⟨141, 3999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨353, 9999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk024_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨343, 9999⟩, ⟨707, 19999⟩⟩ claim7Chunk024Tree = true := by decide +kernel

theorem claim7Chunk024 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨343, 9999⟩, ⟨707, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk024_ok

private def claim7Chunk025Tree : Tree :=
  (.scale ⟨359, 9999⟩
    (.scale ⟨89, 2499⟩
      (.scale ⟨709, 19999⟩
        (.scale ⟨177, 4999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.leaf ⟨10, .unshifted, false, false⟩))
        (.scale ⟨71, 1999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨711, 19999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩))))
      (.scale ⟨143, 3999⟩
        (.scale ⟨713, 19999⟩
          (.leaf ⟨10, .unshifted, false, false⟩)
          (.scale ⟨357, 9999⟩
            (.leaf ⟨10, .unshifted, false, false⟩)
            (.leaf ⟨10, .unshifted, false, false⟩)))
        (.scale ⟨179, 4999⟩
          (.leaf ⟨10, .unshifted, false, true⟩)
          (.scale ⟨717, 19999⟩
            (.leaf ⟨10, .unshifted, false, true⟩)
            (.leaf ⟨10, .unshifted, false, true⟩)))))
    (.scale ⟨723, 19999⟩
      (.scale ⟨9, 249⟩
        (.scale ⟨719, 19999⟩
          (.leaf ⟨10, .unshifted, false, true⟩)
          (.leaf ⟨10, .unshifted, false, true⟩))
        (.scale ⟨721, 19999⟩
          (.leaf ⟨10, .unshifted, false, true⟩)
          (.scale ⟨361, 9999⟩
            (.leaf ⟨10, .unshifted, false, true⟩)
            (.leaf ⟨10, .unshifted, false, true⟩))))
      (.scale ⟨363, 9999⟩
        (.scale ⟨181, 4999⟩
          (.leaf ⟨9, .length, true, false⟩)
          (.scale ⟨29, 799⟩
            (.leaf ⟨9, .length, true, false⟩)
            (.leaf ⟨9, .length, true, false⟩)))
        (.scale ⟨727, 19999⟩
          (.leaf ⟨9, .length, true, false⟩)
          (.scale ⟨91, 2499⟩
            (.leaf ⟨9, .length, true, false⟩)
            (.leaf ⟨9, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk025_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨707, 19999⟩, ⟨729, 19999⟩⟩ claim7Chunk025Tree = true := by decide +kernel

theorem claim7Chunk025 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨707, 19999⟩, ⟨729, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk025_ok

private def claim7Chunk026Tree : Tree :=
  (.scale ⟨739, 19999⟩
    (.scale ⟨367, 9999⟩
      (.scale ⟨731, 19999⟩
        (.scale ⟨73, 1999⟩
          (.leaf ⟨9, .length, true, false⟩)
          (.leaf ⟨9, .length, true, false⟩))
        (.scale ⟨183, 4999⟩
          (.leaf ⟨9, .length, true, false⟩)
          (.scale ⟨733, 19999⟩
            (.leaf ⟨9, .length, true, false⟩)
            (.leaf ⟨9, .length, true, false⟩))))
      (.scale ⟨23, 624⟩
        (.scale ⟨147, 3999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨737, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨369, 9999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩)))))
    (.scale ⟨93, 2499⟩
      (.scale ⟨741, 19999⟩
        (.scale ⟨37, 999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨371, 9999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨743, 19999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩))))
      (.scale ⟨747, 19999⟩
        (.scale ⟨149, 3999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨373, 9999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩)))
        (.scale ⟨187, 4999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨749, 19999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk026_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨729, 19999⟩, ⟨3, 79⟩⟩ claim7Chunk026Tree = true := by decide +kernel

theorem claim7Chunk026 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨729, 19999⟩, ⟨3, 79⟩⟩ .seven :=
  tree_sound claim7Chunk026_ok

private def claim7Chunk027Tree : Tree :=
  (.scale ⟨761, 19999⟩
    (.scale ⟨151, 3999⟩
      (.scale ⟨47, 1249⟩
        (.scale ⟨751, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨753, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨377, 9999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩))))
      (.scale ⟨379, 9999⟩
        (.scale ⟨189, 4999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨757, 19999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩)))
        (.scale ⟨759, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨19, 499⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩)))))
    (.scale ⟨383, 9999⟩
      (.scale ⟨763, 19999⟩
        (.scale ⟨381, 9999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨191, 4999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨153, 3999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩))))
      (.scale ⟨769, 19999⟩
        (.scale ⟨767, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨24, 624⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩)))
        (.scale ⟨77, 1999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨771, 19999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk027_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 79⟩, ⟨193, 4999⟩⟩ claim7Chunk027Tree = true := by decide +kernel

theorem claim7Chunk027 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨3, 79⟩, ⟨193, 4999⟩⟩ .seven :=
  tree_sound claim7Chunk027_ok

private def claim7Chunk028Tree : Tree :=
  (.scale ⟨391, 9999⟩
    (.scale ⟨777, 19999⟩
      (.scale ⟨387, 9999⟩
        (.scale ⟨773, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨31, 799⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨97, 2499⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩))))
      (.scale ⟨779, 19999⟩
        (.scale ⟨389, 9999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨39, 999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨781, 19999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, false⟩)))))
    (.scale ⟨787, 19999⟩
      (.scale ⟨49, 1249⟩
        (.scale ⟨783, 19999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.leaf ⟨9, .unshifted, false, false⟩))
        (.scale ⟨157, 3999⟩
          (.leaf ⟨9, .unshifted, false, false⟩)
          (.scale ⟨393, 9999⟩
            (.leaf ⟨9, .unshifted, false, false⟩)
            (.leaf ⟨9, .unshifted, false, true⟩))))
      (.scale ⟨79, 1999⟩
        (.scale ⟨197, 4999⟩
          (.leaf ⟨9, .unshifted, false, true⟩)
          (.scale ⟨789, 19999⟩
            (.leaf ⟨9, .unshifted, false, true⟩)
            (.leaf ⟨9, .unshifted, false, true⟩)))
        (.scale ⟨791, 19999⟩
          (.leaf ⟨9, .unshifted, false, true⟩)
          (.scale ⟨99, 2499⟩
            (.leaf ⟨9, .unshifted, false, true⟩)
            (.leaf ⟨9, .unshifted, false, true⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk028_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨193, 4999⟩, ⟨793, 19999⟩⟩ claim7Chunk028Tree = true := by decide +kernel

theorem claim7Chunk028 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨193, 4999⟩, ⟨793, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk028_ok

private def claim7Chunk029Tree : Tree :=
  (.scale ⟨201, 4999⟩
    (.scale ⟨399, 9999⟩
      (.scale ⟨159, 3999⟩
        (.scale ⟨397, 9999⟩
          (.leaf ⟨9, .unshifted, false, true⟩)
          (.leaf ⟨9, .unshifted, false, true⟩))
        (.scale ⟨199, 4999⟩
          (.leaf ⟨9, .unshifted, false, true⟩)
          (.scale ⟨797, 19999⟩
            (.leaf ⟨9, .unshifted, false, true⟩)
            (.leaf ⟨9, .unshifted, false, true⟩))))
      (.scale ⟨801, 19999⟩
        (.scale ⟨799, 19999⟩
          (.leaf ⟨9, .unshifted, false, true⟩)
          (.scale ⟨1, 24⟩
            (.leaf ⟨8, .length, true, false⟩)
            (.leaf ⟨8, .length, false, false⟩)))
        (.scale ⟨401, 9999⟩
          (.leaf ⟨8, .length, false, false⟩)
          (.scale ⟨803, 19999⟩
            (.leaf ⟨8, .length, false, false⟩)
            (.leaf ⟨8, .length, false, false⟩)))))
    (.scale ⟨809, 19999⟩
      (.scale ⟨403, 9999⟩
        (.scale ⟨161, 3999⟩
          (.leaf ⟨8, .length, false, false⟩)
          (.leaf ⟨8, .length, false, false⟩))
        (.scale ⟨807, 19999⟩
          (.leaf ⟨8, .length, false, false⟩)
          (.scale ⟨101, 2499⟩
            (.leaf ⟨8, .length, false, false⟩)
            (.leaf ⟨8, .length, false, false⟩))))
      (.scale ⟨203, 4999⟩
        (.scale ⟨81, 1999⟩
          (.leaf ⟨8, .length, false, false⟩)
          (.scale ⟨811, 19999⟩
            (.leaf ⟨8, .length, false, false⟩)
            (.leaf ⟨8, .length, false, false⟩)))
        (.scale ⟨813, 19999⟩
          (.leaf ⟨8, .length, false, false⟩)
          (.scale ⟨407, 9999⟩
            (.leaf ⟨8, .unshifted, false, false⟩)
            (.leaf ⟨8, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk029_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨793, 19999⟩, ⟨163, 3999⟩⟩ claim7Chunk029Tree = true := by decide +kernel

theorem claim7Chunk029 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨793, 19999⟩, ⟨163, 3999⟩⟩ .seven :=
  tree_sound claim7Chunk029_ok

end Erdos361.Certificates.Row23Windows
