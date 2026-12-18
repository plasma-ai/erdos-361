module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk372Tree : Tree :=
  (.scale ⟨42949, 5119999⟩
    (.scale ⟨85897, 10239999⟩
      (.cutoff ⟨943, 2239⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨943, 2239⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩)))
    (.scale ⟨85899, 10239999⟩
      (.cutoff ⟨943, 2239⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))
      (.cutoff ⟨943, 2239⟩
        (.leaf ⟨40, .length, false, false⟩)
        (.leaf ⟨41, .unshifted, false, false⟩))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk372_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10737, 1279999⟩, ⟨859, 102399⟩⟩ claim5Chunk372Tree = true := by decide +kernel

theorem claim5Chunk372 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨10737, 1279999⟩, ⟨859, 102399⟩⟩ .five :=
  tree_sound claim5Chunk372_ok

private def claim5Chunk373Tree : Tree :=
  (.scale ⟨85901, 10239999⟩
    (.cutoff ⟨943, 2239⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.leaf ⟨41, .unshifted, false, false⟩))
    (.cutoff ⟨943, 2239⟩
      (.leaf ⟨40, .length, false, false⟩)
      (.scale ⟨171803, 20479999⟩
        (.leaf ⟨41, .unshifted, false, false⟩)
        (.scale ⟨343607, 40959999⟩
          (.leaf ⟨41, .unshifted, false, false⟩)
          (.scale ⟨137443, 16383999⟩
            (.cutoff ⟨4043, 9599⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩))
            (.cutoff ⟨4043, 9599⟩
              (.leaf ⟨40, .length, false, false⟩)
              (.leaf ⟨41, .unshifted, false, false⟩)))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk373_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨859, 102399⟩, ⟨42951, 5119999⟩⟩ claim5Chunk373Tree = true := by decide +kernel

theorem claim5Chunk373 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨859, 102399⟩, ⟨42951, 5119999⟩⟩ .five :=
  tree_sound claim5Chunk373_ok

private def claim5Chunk374Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨34361, 4095999⟩
      (.scale ⟨343609, 40959999⟩
        (.scale ⟨687217, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687219, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨343611, 40959999⟩
        (.scale ⟨687221, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687223, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk374_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42951, 5119999⟩, ⟨85903, 10239999⟩⟩ claim5Chunk374Tree = true := by decide +kernel

theorem claim5Chunk374 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨42951, 5119999⟩, ⟨85903, 10239999⟩⟩ .five :=
  tree_sound claim5Chunk374_ok

private def claim5Chunk375Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171807, 20479999⟩
      (.scale ⟨343613, 40959999⟩
        (.scale ⟨27489, 3276799⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687227, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨68723, 8191999⟩
        (.scale ⟨687229, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687231, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk375_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85903, 10239999⟩, ⟨5369, 639999⟩⟩ claim5Chunk375Tree = true := by decide +kernel

theorem claim5Chunk375 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨85903, 10239999⟩, ⟨5369, 639999⟩⟩ .five :=
  tree_sound claim5Chunk375_ok

private def claim5Chunk376Tree : Tree :=
  (.leaf ⟨40, .length, false, false⟩)

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk376_ok : treeOK .five ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5369, 639999⟩, ⟨10739, 1279999⟩⟩ claim5Chunk376Tree = true := by decide +kernel

theorem claim5Chunk376 : Box.Holds ⟨⟨21, 49⟩, ⟨7067, 16799⟩, ⟨5369, 639999⟩, ⟨10739, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk376_ok

private def claim5Chunk377Tree : Tree :=
  (.cutoff ⟨943, 2239⟩
    (.leaf ⟨40, .length, false, false⟩)
    (.scale ⟨171809, 20479999⟩
      (.scale ⟨343617, 40959999⟩
        (.scale ⟨687233, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨137447, 16383999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))
      (.scale ⟨343619, 40959999⟩
        (.scale ⟨687237, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩)))
        (.scale ⟨687239, 81919999⟩
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))
          (.cutoff ⟨4043, 9599⟩
            (.leaf ⟨40, .length, false, false⟩)
            (.leaf ⟨41, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk377_ok : treeOK .five ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨17181, 2047999⟩⟩ claim5Chunk377Tree = true := by decide +kernel

theorem claim5Chunk377 : Box.Holds ⟨⟨7067, 16799⟩, ⟨3539, 8399⟩, ⟨5369, 639999⟩, ⟨17181, 2047999⟩⟩ .five :=
  tree_sound claim5Chunk377_ok

end Erdos361.Certificates.Row23Windows
