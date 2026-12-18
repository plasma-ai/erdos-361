module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk018Tree : Tree :=
  (.scale ⟨29, 4999⟩
    (.scale ⟨231, 39999⟩
      (.leaf ⟨59, .length, false, false⟩)
      (.scale ⟨463, 79999⟩
        (.leaf ⟨59, .length, false, false⟩)
        (.scale ⟨927, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .unshifted, false, false⟩)
            (.leaf ⟨59, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .unshifted, false, false⟩)
            (.leaf ⟨59, .length, false, false⟩)))))
    (.scale ⟨233, 39999⟩
      (.scale ⟨93, 15999⟩
        (.scale ⟨929, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨59, .unshifted, false, false⟩)
            (.leaf ⟨59, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .length, false, false⟩)
            (.leaf ⟨59, .unshifted, false, false⟩)))
        (.scale ⟨931, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .length, false, false⟩)
            (.leaf ⟨59, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .length, false, false⟩)
            (.leaf ⟨59, .unshifted, false, false⟩))))
      (.scale ⟨467, 79999⟩
        (.scale ⟨933, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .length, false, false⟩)
            (.leaf ⟨59, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .length, false, false⟩)
            (.leaf ⟨59, .unshifted, false, false⟩)))
        (.scale ⟨187, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .length, false, false⟩)
            (.leaf ⟨59, .unshifted, false, false⟩))
          (.leaf ⟨58, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk018_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨23, 3999⟩, ⟨117, 19999⟩⟩ claim5Chunk018Tree = true := by decide +kernel

theorem claim5Chunk018 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨23, 3999⟩, ⟨117, 19999⟩⟩ .five :=
  tree_sound claim5Chunk018_ok

private def claim5Chunk019Tree : Tree :=
  (.scale ⟨59, 9999⟩
    (.scale ⟨47, 7999⟩
      (.leaf ⟨58, .length, false, false⟩)
      (.scale ⟨471, 79999⟩
        (.leaf ⟨58, .length, false, false⟩)
        (.scale ⟨943, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .unshifted, false, false⟩)
            (.leaf ⟨58, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .unshifted, false, false⟩)
            (.leaf ⟨58, .length, false, false⟩)))))
    (.scale ⟨237, 39999⟩
      (.scale ⟨473, 79999⟩
        (.scale ⟨189, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨58, .unshifted, false, false⟩)
            (.leaf ⟨58, .length, false, false⟩))
          (.leaf ⟨58, .unshifted, false, false⟩))
        (.scale ⟨947, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .length, false, false⟩)
            (.leaf ⟨58, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .length, false, false⟩)
            (.leaf ⟨58, .unshifted, false, false⟩))))
      (.scale ⟨19, 3199⟩
        (.scale ⟨949, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .length, false, false⟩)
            (.leaf ⟨58, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .length, false, false⟩)
            (.leaf ⟨58, .unshifted, false, false⟩)))
        (.scale ⟨951, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .length, false, false⟩)
            (.leaf ⟨58, .unshifted, false, false⟩))
          (.leaf ⟨57, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk019_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨117, 19999⟩, ⟨119, 19999⟩⟩ claim5Chunk019Tree = true := by decide +kernel

theorem claim5Chunk019 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨117, 19999⟩, ⟨119, 19999⟩⟩ .five :=
  tree_sound claim5Chunk019_ok

private def claim5Chunk020Tree : Tree :=
  (.scale ⟨3, 499⟩
    (.scale ⟨239, 39999⟩
      (.leaf ⟨57, .length, false, false⟩)
      (.scale ⟨479, 79999⟩
        (.leaf ⟨57, .length, false, false⟩)
        (.scale ⟨959, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .unshifted, false, false⟩)
            (.leaf ⟨57, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .unshifted, false, false⟩)
            (.leaf ⟨57, .length, false, false⟩)))))
    (.scale ⟨241, 39999⟩
      (.scale ⟨481, 79999⟩
        (.scale ⟨961, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨57, .unshifted, false, false⟩)
            (.leaf ⟨57, .length, false, false⟩))
          (.leaf ⟨57, .unshifted, false, false⟩))
        (.scale ⟨963, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .length, false, false⟩)
            (.leaf ⟨57, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .length, false, false⟩)
            (.leaf ⟨57, .unshifted, false, false⟩))))
      (.scale ⟨483, 79999⟩
        (.scale ⟨193, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .length, false, false⟩)
            (.leaf ⟨57, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .length, false, false⟩)
            (.leaf ⟨57, .unshifted, false, false⟩)))
        (.scale ⟨967, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .length, false, false⟩)
            (.leaf ⟨57, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .length, false, false⟩)
            (.leaf ⟨57, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk020_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨119, 19999⟩, ⟨121, 19999⟩⟩ claim5Chunk020Tree = true := by decide +kernel

theorem claim5Chunk020 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨119, 19999⟩, ⟨121, 19999⟩⟩ .five :=
  tree_sound claim5Chunk020_ok

private def claim5Chunk021Tree : Tree :=
  (.scale ⟨61, 9999⟩
    (.scale ⟨243, 39999⟩
      (.leaf ⟨56, .length, false, false⟩)
      (.scale ⟨487, 79999⟩
        (.leaf ⟨56, .length, false, false⟩)
        (.scale ⟨39, 6399⟩
          (.leaf ⟨56, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .unshifted, false, false⟩)
            (.leaf ⟨56, .length, false, false⟩)))))
    (.scale ⟨49, 7999⟩
      (.scale ⟨489, 79999⟩
        (.scale ⟨977, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .unshifted, false, false⟩)
            (.leaf ⟨56, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨56, .unshifted, false, false⟩)
            (.leaf ⟨56, .length, false, false⟩)))
        (.leaf ⟨56, .unshifted, false, false⟩))
      (.scale ⟨491, 79999⟩
        (.scale ⟨981, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .length, false, false⟩)
            (.leaf ⟨56, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .length, false, false⟩)
            (.leaf ⟨56, .unshifted, false, false⟩)))
        (.scale ⟨983, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .length, false, false⟩)
            (.leaf ⟨56, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .length, false, false⟩)
            (.leaf ⟨56, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk021_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨121, 19999⟩, ⟨123, 19999⟩⟩ claim5Chunk021Tree = true := by decide +kernel

theorem claim5Chunk021 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨121, 19999⟩, ⟨123, 19999⟩⟩ .five :=
  tree_sound claim5Chunk021_ok

private def claim5Chunk022Tree : Tree :=
  (.scale ⟨31, 4999⟩
    (.scale ⟨247, 39999⟩
      (.scale ⟨493, 79999⟩
        (.scale ⟨197, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .length, false, false⟩)
            (.leaf ⟨56, .unshifted, false, false⟩))
          (.leaf ⟨55, .length, false, false⟩))
        (.leaf ⟨55, .length, false, false⟩))
      (.leaf ⟨55, .length, false, false⟩))
    (.scale ⟨249, 39999⟩
      (.scale ⟨497, 79999⟩
        (.scale ⟨993, 159999⟩
          (.leaf ⟨55, .length, false, false⟩)
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .unshifted, false, false⟩)
            (.leaf ⟨55, .length, false, false⟩)))
        (.scale ⟨199, 31999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .unshifted, false, false⟩)
            (.leaf ⟨55, .length, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨55, .unshifted, false, false⟩)
            (.leaf ⟨55, .length, false, false⟩))))
      (.scale ⟨499, 79999⟩
        (.leaf ⟨55, .unshifted, false, false⟩)
        (.scale ⟨999, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.leaf ⟨55, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.leaf ⟨55, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk022_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨123, 19999⟩, ⟨1, 159⟩⟩ claim5Chunk022Tree = true := by decide +kernel

theorem claim5Chunk022 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨123, 19999⟩, ⟨1, 159⟩⟩ .five :=
  tree_sound claim5Chunk022_ok

private def claim5Chunk023Tree : Tree :=
  (.scale ⟨63, 9999⟩
    (.scale ⟨251, 39999⟩
      (.scale ⟨501, 79999⟩
        (.scale ⟨1001, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.leaf ⟨55, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.leaf ⟨55, .unshifted, false, false⟩)))
        (.scale ⟨1003, 159999⟩
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.leaf ⟨55, .unshifted, false, false⟩))
          (.cutoff ⟨3539, 8399⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.leaf ⟨55, .unshifted, false, false⟩))))
      (.leaf ⟨54, .length, false, false⟩))
    (.scale ⟨127, 19999⟩
      (.scale ⟨253, 39999⟩
        (.scale ⟨101, 15999⟩
          (.leaf ⟨54, .length, false, false⟩)
          (.scale ⟨1011, 159999⟩
            (.leaf ⟨54, .length, false, false⟩)
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨54, .unshifted, false, false⟩)
              (.leaf ⟨54, .length, false, false⟩))))
        (.scale ⟨507, 79999⟩
          (.scale ⟨1013, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨54, .unshifted, false, false⟩)
              (.leaf ⟨54, .length, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨54, .unshifted, false, false⟩)
              (.leaf ⟨54, .length, false, false⟩)))
          (.leaf ⟨54, .unshifted, false, false⟩)))
      (.scale ⟨51, 7999⟩
        (.scale ⟨509, 79999⟩
          (.scale ⟨1017, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨53, .length, false, false⟩)
              (.leaf ⟨54, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨53, .length, false, false⟩)
              (.leaf ⟨54, .unshifted, false, false⟩)))
          (.scale ⟨1019, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨53, .length, false, false⟩)
              (.leaf ⟨54, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨53, .length, false, false⟩)
              (.leaf ⟨54, .unshifted, false, false⟩))))
        (.scale ⟨511, 79999⟩
          (.scale ⟨1021, 159999⟩
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨53, .length, false, false⟩)
              (.leaf ⟨54, .unshifted, false, false⟩))
            (.cutoff ⟨3539, 8399⟩
              (.leaf ⟨53, .length, false, false⟩)
              (.leaf ⟨54, .unshifted, false, false⟩)))
          (.leaf ⟨53, .length, false, false⟩)))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk023_ok : treeOK .five ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 159⟩, ⟨4, 624⟩⟩ claim5Chunk023Tree = true := by decide +kernel

theorem claim5Chunk023 : Box.Holds ⟨⟨21, 49⟩, ⟨71, 167⟩, ⟨1, 159⟩, ⟨4, 624⟩⟩ .five :=
  tree_sound claim5Chunk023_ok

end Erdos361.Certificates.Row23Windows
