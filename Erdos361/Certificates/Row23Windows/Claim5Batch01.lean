module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk006Tree : Tree :=
  (.scale ⟨17, 3999⟩
    (.scale ⟨21, 4999⟩
      (.scale ⟨167, 39999⟩
        (.leaf ⟨82, .length, false, false⟩)
        (.scale ⟨67, 15999⟩
          (.scale ⟨669, 159999⟩
            (.leaf ⟨82, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨81, .length, false, false⟩)
              (.leaf ⟨82, .length, false, false⟩)))
          (.leaf ⟨81, .length, false, false⟩)))
      (.scale ⟨169, 39999⟩
        (.leaf ⟨81, .length, false, false⟩)
        (.scale ⟨339, 79999⟩
          (.scale ⟨677, 159999⟩
            (.leaf ⟨81, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨80, .length, false, false⟩)
              (.leaf ⟨81, .length, false, false⟩)))
          (.scale ⟨679, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨80, .length, false, false⟩)
              (.leaf ⟨81, .unshifted, false, false⟩))
            (.leaf ⟨80, .length, false, false⟩)))))
    (.scale ⟨43, 9999⟩
      (.scale ⟨171, 39999⟩
        (.leaf ⟨80, .length, false, false⟩)
        (.scale ⟨343, 79999⟩
          (.leaf ⟨80, .length, false, false⟩)
          (.scale ⟨687, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨79, .length, false, false⟩)
              (.leaf ⟨80, .length, false, false⟩))
            (.leaf ⟨79, .length, false, false⟩))))
      (.scale ⟨173, 39999⟩
        (.leaf ⟨79, .length, false, false⟩)
        (.scale ⟨347, 79999⟩
          (.leaf ⟨79, .length, false, false⟩)
          (.scale ⟨139, 31999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨78, .length, false, false⟩)
              (.leaf ⟨79, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨78, .length, false, false⟩)
              (.leaf ⟨79, .unshifted, false, false⟩)))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk006_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 19999⟩, ⟨87, 19999⟩⟩ claim5Chunk006Tree = true := by decide +kernel

theorem claim5Chunk006 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨83, 19999⟩, ⟨87, 19999⟩⟩ .five :=
  tree_sound claim5Chunk006_ok

private def claim5Chunk007Tree : Tree :=
  (.scale ⟨89, 19999⟩
    (.scale ⟨11, 2499⟩
      (.scale ⟨7, 1599⟩
        (.leaf ⟨78, .length, false, false⟩)
        (.scale ⟨351, 79999⟩
          (.leaf ⟨78, .length, false, false⟩)
          (.scale ⟨703, 159999⟩
            (.leaf ⟨78, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨77, .length, false, false⟩)
              (.leaf ⟨78, .length, false, false⟩)))))
      (.scale ⟨177, 39999⟩
        (.scale ⟨353, 79999⟩
          (.scale ⟨141, 31999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨77, .length, false, false⟩)
              (.leaf ⟨78, .unshifted, false, false⟩))
            (.leaf ⟨77, .length, false, false⟩))
          (.leaf ⟨77, .length, false, false⟩))
        (.leaf ⟨77, .length, false, false⟩)))
    (.scale ⟨9, 1999⟩
      (.scale ⟨179, 39999⟩
        (.scale ⟨357, 79999⟩
          (.scale ⟨713, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨76, .length, false, false⟩)
              (.leaf ⟨77, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨76, .length, false, false⟩)
              (.leaf ⟨77, .unshifted, false, false⟩)))
          (.leaf ⟨76, .length, false, false⟩))
        (.leaf ⟨76, .length, false, false⟩))
      (.scale ⟨181, 39999⟩
        (.scale ⟨361, 79999⟩
          (.scale ⟨721, 159999⟩
            (.leaf ⟨76, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨75, .length, false, false⟩)
              (.leaf ⟨76, .length, false, false⟩)))
          (.scale ⟨723, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨75, .length, false, false⟩)
              (.leaf ⟨76, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨75, .length, false, false⟩)
              (.leaf ⟨76, .unshifted, false, false⟩))))
        (.leaf ⟨75, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk007_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨87, 19999⟩, ⟨91, 19999⟩⟩ claim5Chunk007Tree = true := by decide +kernel

theorem claim5Chunk007 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨87, 19999⟩, ⟨91, 19999⟩⟩ .five :=
  tree_sound claim5Chunk007_ok

private def claim5Chunk008Tree : Tree :=
  (.scale ⟨93, 19999⟩
    (.scale ⟨23, 4999⟩
      (.scale ⟨183, 39999⟩
        (.scale ⟨73, 15999⟩
          (.leaf ⟨75, .length, false, false⟩)
          (.scale ⟨731, 159999⟩
            (.leaf ⟨75, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨74, .length, false, false⟩)
              (.leaf ⟨75, .length, false, false⟩))))
        (.scale ⟨367, 79999⟩
          (.scale ⟨733, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨74, .length, false, false⟩)
              (.leaf ⟨75, .unshifted, false, false⟩))
            (.leaf ⟨74, .length, false, false⟩))
          (.leaf ⟨74, .length, false, false⟩)))
      (.scale ⟨37, 7999⟩
        (.leaf ⟨74, .length, false, false⟩)
        (.scale ⟨371, 79999⟩
          (.scale ⟨741, 159999⟩
            (.leaf ⟨74, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨73, .length, false, false⟩)
              (.leaf ⟨74, .length, false, false⟩)))
          (.scale ⟨743, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨73, .length, false, false⟩)
              (.leaf ⟨74, .unshifted, false, false⟩))
            (.leaf ⟨73, .length, false, false⟩)))))
    (.scale ⟨47, 9999⟩
      (.scale ⟨187, 39999⟩
        (.leaf ⟨73, .length, false, false⟩)
        (.scale ⟨3, 639⟩
          (.leaf ⟨73, .length, false, false⟩)
          (.scale ⟨751, 159999⟩
            (.leaf ⟨73, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨72, .length, false, false⟩)
              (.leaf ⟨73, .length, false, false⟩)))))
      (.scale ⟨189, 39999⟩
        (.scale ⟨377, 79999⟩
          (.scale ⟨753, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨72, .length, false, false⟩)
              (.leaf ⟨73, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨72, .length, false, false⟩)
              (.leaf ⟨73, .unshifted, false, false⟩)))
          (.leaf ⟨72, .length, false, false⟩))
        (.leaf ⟨72, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk008_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨91, 19999⟩, ⟨19, 3999⟩⟩ claim5Chunk008Tree = true := by decide +kernel

theorem claim5Chunk008 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨91, 19999⟩, ⟨19, 3999⟩⟩ .five :=
  tree_sound claim5Chunk008_ok

private def claim5Chunk009Tree : Tree :=
  (.scale ⟨3, 624⟩
    (.scale ⟨191, 39999⟩
      (.scale ⟨381, 79999⟩
        (.scale ⟨761, 159999⟩
          (.leaf ⟨72, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨71, .length, false, false⟩)
            (.leaf ⟨72, .length, false, false⟩)))
        (.scale ⟨763, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨71, .length, false, false⟩)
            (.leaf ⟨72, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨71, .length, false, false⟩)
            (.leaf ⟨72, .unshifted, false, false⟩))))
      (.leaf ⟨71, .length, false, false⟩))
    (.scale ⟨97, 19999⟩
      (.scale ⟨193, 39999⟩
        (.leaf ⟨71, .length, false, false⟩)
        (.scale ⟨387, 79999⟩
          (.scale ⟨773, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨70, .length, false, false⟩)
              (.leaf ⟨71, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨70, .length, false, false⟩)
              (.leaf ⟨71, .unshifted, false, false⟩)))
          (.scale ⟨31, 6399⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨70, .length, false, false⟩)
              (.leaf ⟨71, .unshifted, false, false⟩))
            (.leaf ⟨70, .length, false, false⟩))))
      (.scale ⟨39, 7999⟩
        (.leaf ⟨70, .length, false, false⟩)
        (.scale ⟨391, 79999⟩
          (.leaf ⟨70, .length, false, false⟩)
          (.scale ⟨783, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨69, .length, false, false⟩)
              (.leaf ⟨70, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨69, .length, false, false⟩)
              (.leaf ⟨70, .length, false, false⟩)))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk009_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 3999⟩, ⟨49, 9999⟩⟩ claim5Chunk009Tree = true := by decide +kernel

theorem claim5Chunk009 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨19, 3999⟩, ⟨49, 9999⟩⟩ .five :=
  tree_sound claim5Chunk009_ok

private def claim5Chunk010Tree : Tree :=
  (.scale ⟨1, 199⟩
    (.scale ⟨99, 19999⟩
      (.scale ⟨197, 39999⟩
        (.scale ⟨393, 79999⟩
          (.scale ⟨157, 31999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨69, .length, false, false⟩)
              (.leaf ⟨70, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨69, .length, false, false⟩)
              (.leaf ⟨70, .unshifted, false, false⟩)))
          (.leaf ⟨69, .length, false, false⟩))
        (.leaf ⟨69, .length, false, false⟩))
      (.scale ⟨199, 39999⟩
        (.scale ⟨397, 79999⟩
          (.leaf ⟨69, .length, false, false⟩)
          (.scale ⟨159, 31999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨68, .length, false, false⟩)
              (.leaf ⟨69, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨68, .length, false, false⟩)
              (.leaf ⟨69, .unshifted, false, false⟩))))
        (.scale ⟨399, 79999⟩
          (.scale ⟨797, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨68, .length, false, false⟩)
              (.leaf ⟨69, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨68, .length, false, false⟩)
              (.leaf ⟨69, .unshifted, false, false⟩)))
          (.leaf ⟨68, .length, false, false⟩))))
    (.scale ⟨101, 19999⟩
      (.scale ⟨201, 39999⟩
        (.leaf ⟨68, .length, false, false⟩)
        (.scale ⟨403, 79999⟩
          (.scale ⟨161, 31999⟩
            (.leaf ⟨68, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨67, .length, false, false⟩)
              (.leaf ⟨68, .length, false, false⟩)))
          (.scale ⟨807, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨67, .length, false, false⟩)
              (.leaf ⟨68, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨67, .length, false, false⟩)
              (.leaf ⟨68, .unshifted, false, false⟩)))))
      (.scale ⟨203, 39999⟩
        (.scale ⟨81, 15999⟩
          (.scale ⟨809, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨67, .length, false, false⟩)
              (.leaf ⟨68, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨67, .length, false, false⟩)
              (.leaf ⟨68, .unshifted, false, false⟩)))
          (.leaf ⟨67, .length, false, false⟩))
        (.leaf ⟨67, .length, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk010_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨49, 9999⟩, ⟨51, 9999⟩⟩ claim5Chunk010Tree = true := by decide +kernel

theorem claim5Chunk010 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨49, 9999⟩, ⟨51, 9999⟩⟩ .five :=
  tree_sound claim5Chunk010_ok

private def claim5Chunk011Tree : Tree :=
  (.scale ⟨103, 19999⟩
    (.scale ⟨41, 7999⟩
      (.scale ⟨409, 79999⟩
        (.scale ⟨817, 159999⟩
          (.leaf ⟨67, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨67, .unshifted, false, false⟩)
            (.leaf ⟨67, .length, false, false⟩)))
        (.scale ⟨819, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨66, .length, false, false⟩)
            (.leaf ⟨67, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨66, .length, false, false⟩)
            (.leaf ⟨67, .unshifted, false, false⟩))))
      (.scale ⟨411, 79999⟩
        (.scale ⟨821, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨66, .length, false, false⟩)
            (.leaf ⟨67, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨66, .length, false, false⟩)
            (.leaf ⟨67, .unshifted, false, false⟩)))
        (.leaf ⟨66, .length, false, false⟩)))
    (.scale ⟨207, 39999⟩
      (.leaf ⟨66, .length, false, false⟩)
      (.scale ⟨83, 15999⟩
        (.scale ⟨829, 159999⟩
          (.leaf ⟨66, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨66, .unshifted, false, false⟩)
            (.leaf ⟨66, .length, false, false⟩)))
        (.scale ⟨831, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨65, .length, false, false⟩)
            (.leaf ⟨66, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨65, .length, false, false⟩)
            (.leaf ⟨66, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk011_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨51, 9999⟩, ⟨13, 2499⟩⟩ claim5Chunk011Tree = true := by decide +kernel

theorem claim5Chunk011 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨51, 9999⟩, ⟨13, 2499⟩⟩ .five :=
  tree_sound claim5Chunk011_ok

end Erdos361.Certificates.Row23Windows
