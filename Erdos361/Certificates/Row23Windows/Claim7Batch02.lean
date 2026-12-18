module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.seven` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim7Chunk012Tree : Tree :=
  (.scale ⟨219, 9999⟩
    (.scale ⟨433, 19999⟩
      (.scale ⟨43, 1999⟩
        (.scale ⟨429, 19999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.leaf ⟨17, .unshifted, false, false⟩))
        (.scale ⟨431, 19999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.scale ⟨27, 1249⟩
            (.leaf ⟨17, .unshifted, false, false⟩)
            (.leaf ⟨17, .unshifted, false, false⟩))))
      (.scale ⟨87, 3999⟩
        (.scale ⟨217, 9999⟩
          (.leaf ⟨17, .unshifted, false, false⟩)
          (.leaf ⟨16, .length, true, false⟩))
        (.scale ⟨109, 4999⟩
          (.leaf ⟨16, .length, true, false⟩)
          (.scale ⟨437, 19999⟩
            (.leaf ⟨16, .length, true, false⟩)
            (.leaf ⟨16, .length, true, false⟩)))))
    (.scale ⟨443, 19999⟩
      (.scale ⟨11, 499⟩
        (.scale ⟨439, 19999⟩
          (.leaf ⟨16, .length, true, false⟩)
          (.leaf ⟨16, .length, true, false⟩))
        (.scale ⟨441, 19999⟩
          (.leaf ⟨16, .length, true, false⟩)
          (.scale ⟨221, 9999⟩
            (.leaf ⟨16, .unshifted, false, false⟩)
            (.leaf ⟨16, .unshifted, false, false⟩))))
      (.scale ⟨223, 9999⟩
        (.scale ⟨111, 4999⟩
          (.leaf ⟨16, .unshifted, false, false⟩)
          (.scale ⟨89, 3999⟩
            (.leaf ⟨16, .unshifted, false, false⟩)
            (.leaf ⟨16, .unshifted, false, false⟩)))
        (.scale ⟨447, 19999⟩
          (.leaf ⟨16, .unshifted, false, false⟩)
          (.scale ⟨14, 624⟩
            (.leaf ⟨16, .unshifted, false, false⟩)
            (.leaf ⟨16, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk012_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨107, 4999⟩, ⟨449, 19999⟩⟩ claim7Chunk012Tree = true := by decide +kernel

theorem claim7Chunk012 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨107, 4999⟩, ⟨449, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk012_ok

private def claim7Chunk013Tree : Tree :=
  (.scale ⟨23, 999⟩
    (.scale ⟨227, 9999⟩
      (.scale ⟨451, 19999⟩
        (.scale ⟨9, 399⟩
          (.leaf ⟨16, .unshifted, false, false⟩)
          (.leaf ⟨16, .unshifted, false, false⟩))
        (.scale ⟨113, 4999⟩
          (.leaf ⟨16, .unshifted, false, false⟩)
          (.scale ⟨453, 19999⟩
            (.leaf ⟨16, .unshifted, false, false⟩)
            (.leaf ⟨16, .unshifted, false, false⟩))))
      (.scale ⟨457, 19999⟩
        (.scale ⟨91, 3999⟩
          (.leaf ⟨16, .unshifted, false, false⟩)
          (.scale ⟨57, 2499⟩
            (.leaf ⟨16, .unshifted, false, false⟩)
            (.leaf ⟨16, .unshifted, false, false⟩)))
        (.scale ⟨229, 9999⟩
          (.leaf ⟨16, .unshifted, false, false⟩)
          (.scale ⟨459, 19999⟩
            (.leaf ⟨16, .unshifted, false, false⟩)
            (.leaf ⟨16, .unshifted, false, false⟩)))))
    (.scale ⟨93, 3999⟩
      (.scale ⟨231, 9999⟩
        (.scale ⟨461, 19999⟩
          (.leaf ⟨15, .length, true, false⟩)
          (.leaf ⟨15, .length, true, false⟩))
        (.scale ⟨463, 19999⟩
          (.leaf ⟨15, .length, true, false⟩)
          (.scale ⟨29, 1249⟩
            (.leaf ⟨15, .length, true, false⟩)
            (.leaf ⟨15, .length, true, false⟩))))
      (.scale ⟨117, 4999⟩
        (.scale ⟨233, 9999⟩
          (.leaf ⟨15, .length, true, false⟩)
          (.scale ⟨467, 19999⟩
            (.leaf ⟨15, .length, true, false⟩)
            (.leaf ⟨15, .unshifted, false, false⟩)))
        (.scale ⟨469, 19999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.scale ⟨47, 1999⟩
            (.leaf ⟨15, .unshifted, false, false⟩)
            (.leaf ⟨15, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk013_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨449, 19999⟩, ⟨471, 19999⟩⟩ claim7Chunk013Tree = true := by decide +kernel

theorem claim7Chunk013 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨449, 19999⟩, ⟨471, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk013_ok

private def claim7Chunk014Tree : Tree :=
  (.scale ⟨481, 19999⟩
    (.scale ⟨119, 4999⟩
      (.scale ⟨473, 19999⟩
        (.scale ⟨59, 2499⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.leaf ⟨15, .unshifted, false, false⟩))
        (.scale ⟨237, 9999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.scale ⟨19, 799⟩
            (.leaf ⟨15, .unshifted, false, false⟩)
            (.leaf ⟨15, .unshifted, false, false⟩))))
      (.scale ⟨239, 9999⟩
        (.scale ⟨477, 19999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.leaf ⟨15, .unshifted, false, false⟩))
        (.scale ⟨479, 19999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.scale ⟨3, 124⟩
            (.leaf ⟨15, .unshifted, false, false⟩)
            (.leaf ⟨15, .unshifted, false, false⟩)))))
    (.scale ⟨243, 9999⟩
      (.scale ⟨483, 19999⟩
        (.scale ⟨241, 9999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.leaf ⟨15, .unshifted, false, false⟩))
        (.scale ⟨121, 4999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.scale ⟨97, 3999⟩
            (.leaf ⟨15, .unshifted, false, false⟩)
            (.leaf ⟨15, .unshifted, false, false⟩))))
      (.scale ⟨489, 19999⟩
        (.scale ⟨487, 19999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.scale ⟨61, 2499⟩
            (.leaf ⟨15, .unshifted, false, false⟩)
            (.leaf ⟨15, .unshifted, false, false⟩)))
        (.scale ⟨49, 1999⟩
          (.leaf ⟨15, .unshifted, false, false⟩)
          (.scale ⟨491, 19999⟩
            (.leaf ⟨14, .length, true, false⟩)
            (.leaf ⟨14, .length, true, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk014_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨471, 19999⟩, ⟨123, 4999⟩⟩ claim7Chunk014Tree = true := by decide +kernel

theorem claim7Chunk014 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨471, 19999⟩, ⟨123, 4999⟩⟩ .seven :=
  tree_sound claim7Chunk014_ok

private def claim7Chunk015Tree : Tree :=
  (.scale ⟨503, 19999⟩
    (.scale ⟨497, 19999⟩
      (.scale ⟨247, 9999⟩
        (.scale ⟨493, 19999⟩
          (.leaf ⟨14, .length, true, false⟩)
          (.leaf ⟨14, .length, true, false⟩))
        (.scale ⟨99, 3999⟩
          (.leaf ⟨14, .length, true, false⟩)
          (.scale ⟨31, 1249⟩
            (.leaf ⟨14, .length, true, false⟩)
            (.leaf ⟨14, .length, true, false⟩))))
      (.scale ⟨1, 39⟩
        (.scale ⟨249, 9999⟩
          (.leaf ⟨14, .length, true, false⟩)
          (.scale ⟨499, 19999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩)))
        (.scale ⟨501, 19999⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.scale ⟨251, 9999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩)))))
    (.scale ⟨127, 4999⟩
      (.scale ⟨101, 3999⟩
        (.scale ⟨63, 2499⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.leaf ⟨14, .unshifted, false, false⟩))
        (.scale ⟨253, 9999⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.scale ⟨507, 19999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩))))
      (.scale ⟨511, 19999⟩
        (.scale ⟨509, 19999⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.scale ⟨51, 1999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩)))
        (.scale ⟨16, 624⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.scale ⟨513, 19999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk015_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨123, 4999⟩, ⟨257, 9999⟩⟩ claim7Chunk015Tree = true := by decide +kernel

theorem claim7Chunk015 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨123, 4999⟩, ⟨257, 9999⟩⟩ .seven :=
  tree_sound claim7Chunk015_ok

private def claim7Chunk016Tree : Tree :=
  (.scale ⟨131, 4999⟩
    (.scale ⟨519, 19999⟩
      (.scale ⟨129, 4999⟩
        (.scale ⟨103, 3999⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.leaf ⟨14, .unshifted, false, false⟩))
        (.scale ⟨517, 19999⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.scale ⟨259, 9999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩))))
      (.scale ⟨521, 19999⟩
        (.scale ⟨13, 499⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.leaf ⟨14, .unshifted, false, false⟩))
        (.scale ⟨261, 9999⟩
          (.leaf ⟨14, .unshifted, false, false⟩)
          (.scale ⟨523, 19999⟩
            (.leaf ⟨14, .unshifted, false, false⟩)
            (.leaf ⟨14, .unshifted, false, false⟩)))))
    (.scale ⟨529, 19999⟩
      (.scale ⟨263, 9999⟩
        (.scale ⟨21, 799⟩
          (.leaf ⟨13, .length, true, false⟩)
          (.leaf ⟨13, .length, true, false⟩))
        (.scale ⟨527, 19999⟩
          (.leaf ⟨13, .length, true, false⟩)
          (.scale ⟨33, 1249⟩
            (.leaf ⟨13, .length, true, false⟩)
            (.leaf ⟨13, .length, true, false⟩))))
      (.scale ⟨133, 4999⟩
        (.scale ⟨53, 1999⟩
          (.leaf ⟨13, .length, true, false⟩)
          (.scale ⟨531, 19999⟩
            (.leaf ⟨13, .length, true, false⟩)
            (.leaf ⟨13, .length, true, false⟩)))
        (.scale ⟨533, 19999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨267, 9999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk016_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 9999⟩, ⟨107, 3999⟩⟩ claim7Chunk016Tree = true := by decide +kernel

theorem claim7Chunk016 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨257, 9999⟩, ⟨107, 3999⟩⟩ .seven :=
  tree_sound claim7Chunk016_ok

private def claim7Chunk017Tree : Tree :=
  (.scale ⟨273, 9999⟩
    (.scale ⟨27, 999⟩
      (.scale ⟨537, 19999⟩
        (.scale ⟨67, 2499⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.leaf ⟨13, .unshifted, false, false⟩))
        (.scale ⟨269, 9999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨539, 19999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩))))
      (.scale ⟨543, 19999⟩
        (.scale ⟨541, 19999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨271, 9999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩)))
        (.scale ⟨17, 624⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨109, 3999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩)))))
    (.scale ⟨551, 19999⟩
      (.scale ⟨137, 4999⟩
        (.scale ⟨547, 19999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.leaf ⟨13, .unshifted, false, false⟩))
        (.scale ⟨549, 19999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨11, 399⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩))))
      (.scale ⟨277, 9999⟩
        (.scale ⟨69, 2499⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨553, 19999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩)))
        (.scale ⟨111, 3999⟩
          (.leaf ⟨13, .unshifted, false, false⟩)
          (.scale ⟨139, 4999⟩
            (.leaf ⟨13, .unshifted, false, false⟩)
            (.leaf ⟨13, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim7Chunk017_ok : treeOK .seven ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨107, 3999⟩, ⟨557, 19999⟩⟩ claim7Chunk017Tree = true := by decide +kernel

theorem claim7Chunk017 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨107, 3999⟩, ⟨557, 19999⟩⟩ .seven :=
  tree_sound claim7Chunk017_ok

end Erdos361.Certificates.Row23Windows
