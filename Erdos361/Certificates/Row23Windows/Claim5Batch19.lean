module

public import Erdos361.Certificates.Row23Windows.Sound

/-! # Row 23 rectangle certificates for `Claim.five` -/

@[expose] public section

namespace Erdos361.Certificates.Row23Windows

private def claim5Chunk114Tree : Tree :=
  (.scale ⟨2093, 255999⟩
    (.cutoff ⟨7067, 16799⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.leaf ⟨42, .unshifted, false, false⟩))
    (.cutoff ⟨7067, 16799⟩
      (.leaf ⟨41, .length, false, false⟩)
      (.scale ⟨20931, 2559999⟩
        (.leaf ⟨42, .unshifted, false, false⟩)
        (.scale ⟨41863, 5119999⟩
          (.leaf ⟨42, .unshifted, false, false⟩)
          (.scale ⟨83727, 10239999⟩
            (.leaf ⟨42, .unshifted, false, false⟩)
            (.cutoff ⟨943, 2239⟩
              (.leaf ⟨41, .length, false, false⟩)
              (.leaf ⟨42, .unshifted, false, false⟩)))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk114_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨327, 39999⟩, ⟨5233, 639999⟩⟩ claim5Chunk114Tree = true := by decide +kernel

theorem claim5Chunk114 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨327, 39999⟩, ⟨5233, 639999⟩⟩ .five :=
  tree_sound claim5Chunk114_ok

private def claim5Chunk115Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20933, 2559999⟩
      (.scale ⟨8373, 1023999⟩
        (.scale ⟨83729, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83731, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41867, 5119999⟩
        (.scale ⟨83733, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16747, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk115_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5233, 639999⟩, ⟨10467, 1279999⟩⟩ claim5Chunk115Tree = true := by decide +kernel

theorem claim5Chunk115 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨5233, 639999⟩, ⟨10467, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk115_ok

private def claim5Chunk116Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨4187, 511999⟩
      (.scale ⟨41869, 5119999⟩
        (.scale ⟨83737, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83739, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41871, 5119999⟩
        (.scale ⟨83741, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83743, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk116_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10467, 1279999⟩, ⟨2617, 319999⟩⟩ claim5Chunk116Tree = true := by decide +kernel

theorem claim5Chunk116 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10467, 1279999⟩, ⟨2617, 319999⟩⟩ .five :=
  tree_sound claim5Chunk116_ok

private def claim5Chunk117Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20937, 2559999⟩
      (.scale ⟨41873, 5119999⟩
        (.scale ⟨16749, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83747, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨67, 8191⟩
        (.scale ⟨83749, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83751, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk117_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2617, 319999⟩, ⟨10469, 1279999⟩⟩ claim5Chunk117Tree = true := by decide +kernel

theorem claim5Chunk117 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨2617, 319999⟩, ⟨10469, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk117_ok

private def claim5Chunk118Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20939, 2559999⟩
      (.scale ⟨41877, 5119999⟩
        (.scale ⟨83753, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨16751, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41879, 5119999⟩
        (.scale ⟨83757, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83759, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk118_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10469, 1279999⟩, ⟨1047, 127999⟩⟩ claim5Chunk118Tree = true := by decide +kernel

theorem claim5Chunk118 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨10469, 1279999⟩, ⟨1047, 127999⟩⟩ .five :=
  tree_sound claim5Chunk118_ok

private def claim5Chunk119Tree : Tree :=
  (.cutoff ⟨7067, 16799⟩
    (.leaf ⟨41, .length, false, false⟩)
    (.scale ⟨20941, 2559999⟩
      (.scale ⟨41881, 5119999⟩
        (.scale ⟨83761, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83763, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))
      (.scale ⟨41883, 5119999⟩
        (.scale ⟨16753, 2047999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩)))
        (.scale ⟨83767, 10239999⟩
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))
          (.cutoff ⟨943, 2239⟩
            (.leaf ⟨41, .length, false, false⟩)
            (.leaf ⟨42, .unshifted, false, false⟩))))))

set_option maxHeartbeats 4000000 in
private theorem claim5Chunk119_ok : treeOK .five ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1047, 127999⟩, ⟨10471, 1279999⟩⟩ claim5Chunk119Tree = true := by decide +kernel

theorem claim5Chunk119 : Box.Holds ⟨⟨21, 49⟩, ⟨3539, 8399⟩, ⟨1047, 127999⟩, ⟨10471, 1279999⟩⟩ .five :=
  tree_sound claim5Chunk119_ok

end Erdos361.Certificates.Row23Windows
