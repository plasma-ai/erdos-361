module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk024Tree : Tree :=
  (.scale ⟨129, 19999⟩
    (.scale ⟨257, 39999⟩
      (.leaf ⟨53, .length, false, false⟩)
      (.scale ⟨103, 15999⟩
        (.leaf ⟨53, .length, false, false⟩)
        (.scale ⟨1031, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨53, .unshifted, false, false⟩)
            (.leaf ⟨53, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨53, .unshifted, false, false⟩)
            (.leaf ⟨53, .length, false, false⟩)))))
    (.scale ⟨259, 39999⟩
      (.scale ⟨517, 79999⟩
        (.scale ⟨1033, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨53, .unshifted, false, false⟩)
            (.leaf ⟨53, .length, false, false⟩))
          (.leaf ⟨53, .unshifted, false, false⟩))
        (.leaf ⟨53, .unshifted, false, false⟩))
      (.scale ⟨519, 79999⟩
        (.scale ⟨1037, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .length, false, false⟩)
            (.leaf ⟨53, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .length, false, false⟩)
            (.leaf ⟨53, .unshifted, false, false⟩)))
        (.scale ⟨1039, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .length, false, false⟩)
            (.leaf ⟨53, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .length, false, false⟩)
            (.leaf ⟨53, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk024_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨4, 624⟩, ⟨13, 1999⟩⟩ claim5Chunk024Tree = true := by decide +kernel

theorem claim5Chunk024 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨4, 624⟩, ⟨13, 1999⟩⟩ .five :=
  tree_sound claim5Chunk024_ok

private def claim5Chunk025Tree : Tree :=
  (.scale ⟨131, 19999⟩
    (.scale ⟨261, 39999⟩
      (.scale ⟨521, 79999⟩
        (.scale ⟨1041, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .length, false, false⟩)
            (.leaf ⟨53, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .length, false, false⟩)
            (.leaf ⟨53, .unshifted, false, false⟩)))
        (.leaf ⟨52, .length, false, false⟩))
      (.leaf ⟨52, .length, false, false⟩))
    (.scale ⟨263, 39999⟩
      (.scale ⟨21, 3199⟩
        (.scale ⟨1049, 159999⟩
          (.leaf ⟨52, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .unshifted, false, false⟩)
            (.leaf ⟨52, .length, false, false⟩)))
        (.scale ⟨1051, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .unshifted, false, false⟩)
            (.leaf ⟨52, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .unshifted, false, false⟩)
            (.leaf ⟨52, .length, false, false⟩))))
      (.scale ⟨527, 79999⟩
        (.scale ⟨1053, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨52, .unshifted, false, false⟩)
            (.leaf ⟨52, .length, false, false⟩))
          (.leaf ⟨52, .unshifted, false, false⟩))
        (.leaf ⟨52, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk025_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 1999⟩, ⟨33, 4999⟩⟩ claim5Chunk025Tree = true := by decide +kernel

theorem claim5Chunk025 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨13, 1999⟩, ⟨33, 4999⟩⟩ .five :=
  tree_sound claim5Chunk025_ok

private def claim5Chunk026Tree : Tree :=
  (.scale ⟨133, 19999⟩
    (.scale ⟨53, 7999⟩
      (.scale ⟨529, 79999⟩
        (.scale ⟨1057, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .length, false, false⟩)
            (.leaf ⟨52, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .length, false, false⟩)
            (.leaf ⟨52, .unshifted, false, false⟩)))
        (.scale ⟨1059, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .length, false, false⟩)
            (.leaf ⟨52, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .length, false, false⟩)
            (.leaf ⟨52, .unshifted, false, false⟩))))
      (.scale ⟨531, 79999⟩
        (.scale ⟨1061, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .length, false, false⟩)
            (.leaf ⟨52, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .length, false, false⟩)
            (.leaf ⟨52, .unshifted, false, false⟩)))
        (.leaf ⟨51, .length, false, false⟩)))
    (.scale ⟨267, 39999⟩
      (.leaf ⟨51, .length, false, false⟩)
      (.scale ⟨107, 15999⟩
        (.scale ⟨1069, 159999⟩
          (.leaf ⟨51, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .unshifted, false, false⟩)
            (.leaf ⟨51, .length, false, false⟩)))
        (.scale ⟨1071, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .unshifted, false, false⟩)
            (.leaf ⟨51, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .unshifted, false, false⟩)
            (.leaf ⟨51, .length, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk026_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 4999⟩, ⟨67, 9999⟩⟩ claim5Chunk026Tree = true := by decide +kernel

theorem claim5Chunk026 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨33, 4999⟩, ⟨67, 9999⟩⟩ .five :=
  tree_sound claim5Chunk026_ok

private def claim5Chunk027Tree : Tree :=
  (.scale ⟨27, 3999⟩
    (.scale ⟨269, 39999⟩
      (.scale ⟨537, 79999⟩
        (.scale ⟨1073, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨51, .unshifted, false, false⟩)
            (.leaf ⟨51, .length, false, false⟩))
          (.leaf ⟨51, .unshifted, false, false⟩))
        (.leaf ⟨51, .unshifted, false, false⟩))
      (.scale ⟨539, 79999⟩
        (.scale ⟨1077, 159999⟩
          (.leaf ⟨51, .unshifted, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .length, false, false⟩)
            (.leaf ⟨51, .unshifted, false, false⟩)))
        (.scale ⟨1079, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .length, false, false⟩)
            (.leaf ⟨51, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .length, false, false⟩)
            (.leaf ⟨51, .unshifted, false, false⟩)))))
    (.scale ⟨271, 39999⟩
      (.scale ⟨541, 79999⟩
        (.scale ⟨1081, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .length, false, false⟩)
            (.leaf ⟨51, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .length, false, false⟩)
            (.leaf ⟨51, .unshifted, false, false⟩)))
        (.scale ⟨1083, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .length, false, false⟩)
            (.leaf ⟨51, .unshifted, false, false⟩))
          (.leaf ⟨50, .length, false, false⟩)))
      (.leaf ⟨50, .length, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk027_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨67, 9999⟩, ⟨17, 2499⟩⟩ claim5Chunk027Tree = true := by decide +kernel

theorem claim5Chunk027 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨67, 9999⟩, ⟨17, 2499⟩⟩ .five :=
  tree_sound claim5Chunk027_ok

private def claim5Chunk028Tree : Tree :=
  (.scale ⟨137, 19999⟩
    (.scale ⟨273, 39999⟩
      (.scale ⟨109, 15999⟩
        (.leaf ⟨50, .length, false, false⟩)
        (.scale ⟨1091, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .unshifted, false, false⟩)
            (.leaf ⟨50, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .unshifted, false, false⟩)
            (.leaf ⟨50, .length, false, false⟩))))
      (.scale ⟨547, 79999⟩
        (.scale ⟨1093, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .unshifted, false, false⟩)
            (.leaf ⟨50, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨50, .unshifted, false, false⟩)
            (.leaf ⟨50, .length, false, false⟩)))
        (.leaf ⟨50, .unshifted, false, false⟩)))
    (.scale ⟨11, 1599⟩
      (.scale ⟨549, 79999⟩
        (.leaf ⟨50, .unshifted, false, false⟩)
        (.scale ⟨1099, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩))))
      (.scale ⟨551, 79999⟩
        (.scale ⟨1101, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩)))
        (.scale ⟨1103, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk028_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 2499⟩, ⟨69, 9999⟩⟩ claim5Chunk028Tree = true := by decide +kernel

theorem claim5Chunk028 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨17, 2499⟩, ⟨69, 9999⟩⟩ .five :=
  tree_sound claim5Chunk028_ok

private def claim5Chunk029Tree : Tree :=
  (.scale ⟨139, 19999⟩
    (.scale ⟨277, 39999⟩
      (.scale ⟨553, 79999⟩
        (.scale ⟨221, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .length, false, false⟩)
            (.leaf ⟨50, .unshifted, false, false⟩))
          (.leaf ⟨49, .length, false, false⟩))
        (.leaf ⟨49, .length, false, false⟩))
      (.leaf ⟨49, .length, false, false⟩))
    (.scale ⟨279, 39999⟩
      (.scale ⟨557, 79999⟩
        (.scale ⟨1113, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .unshifted, false, false⟩)
            (.leaf ⟨49, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .unshifted, false, false⟩)
            (.leaf ⟨49, .length, false, false⟩)))
        (.scale ⟨223, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .unshifted, false, false⟩)
            (.leaf ⟨49, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨49, .unshifted, false, false⟩)
            (.leaf ⟨49, .length, false, false⟩))))
      (.leaf ⟨49, .unshifted, false, false⟩)))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk029_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨69, 9999⟩, ⟨7, 999⟩⟩ claim5Chunk029Tree = true := by decide +kernel

theorem claim5Chunk029 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨69, 9999⟩, ⟨7, 999⟩⟩ .five :=
  tree_sound claim5Chunk029_ok

end Erdos361.Certificates.Row23Windows
