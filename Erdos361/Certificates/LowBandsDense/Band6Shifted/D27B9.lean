module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T0
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T1
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T2
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T3
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T4
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T5
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T6
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T7
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T8
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T9
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T10
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T11
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T12
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T13
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T14
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T15
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T16
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T17
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T18
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T19
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T20
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T21
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T22
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T23
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T24
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T25
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T26
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T27
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T28
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T29
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T30
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T31
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T32
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T33
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T34
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T35
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T36
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T37
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T38
public import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9.T39

/-! # Band-six shifted supports, order 27, target 9, joined from 40 pieces and 14 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Shifted

/-- The supports grown from `[1, 2]` pass. -/
theorem node27_9_n13 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 25 [[1, 2]]) :=
  Kernel.passes_tsupports_children (fuel := 24)
    (L := [[1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 8], [1, 2, 9], [1, 2, 10], [1, 2, 11], [1, 2, 12], [1, 2, 13], [1, 2, 14], [1, 2, 15], [1, 2, 16], [1, 2, 17], [1, 2, 18], [1, 2, 19], [1, 2, 20], [1, 2, 21], [1, 2, 22]] ++ ([[1, 2, 23], [1, 2, 24], [1, 2, 25], [1, 2, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 4 [(⟨0, 0, 1, []⟩, 4), (⟨0, 1, 1, []⟩, 3), (⟨4, 0, 0, [1, 2, 2, 2, 2]⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨3, 1, 3, [2, 2, 2]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, [1, 2, 2, 2, 2]⟩, .strict ⟨1, 0, 0, [2, 2]⟩, .strict ⟨2, 0, 2, [1, 2, 2, 2, 2]⟩, .strict ⟨1, 0, 0, [2, 2]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t1) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[1]` pass. -/
theorem node27_9_n12 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[1]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[1, 2]] ++ ([[1, 3], [1, 4], [1, 5], [1, 6]] ++ ([[1, 7], [1, 8], [1, 9], [1, 10], [1, 11]] ++ ([[1, 12], [1, 13], [1, 14]] ++ ([[1, 15], [1, 16], [1, 17], [1, 18], [1, 19], [1, 20], [1, 21], [1, 22], [1, 23], [1, 24], [1, 25], [1, 26]] ++ [])))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 1, 1, []⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨4, 0, 0, [1, 1, 1, 1, 1, 1, 1]⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node27_9_n13 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t4) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t5) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[2, 4]` pass. -/
theorem node27_9_n11 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 25 [[2, 4]]) :=
  Kernel.passes_tsupports_children (fuel := 24)
    (L := [[2, 4, 5], [2, 4, 6], [2, 4, 7], [2, 4, 8], [2, 4, 9], [2, 4, 10], [2, 4, 11], [2, 4, 12], [2, 4, 13], [2, 4, 14], [2, 4, 15], [2, 4, 16], [2, 4, 17]] ++ ([[2, 4, 18], [2, 4, 19], [2, 4, 20], [2, 4, 21], [2, 4, 22], [2, 4, 23], [2, 4, 24], [2, 4, 25], [2, 4, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 12), (⟨3, 2, 4, [4, 4, 4, 4, 4, 4, 4]⟩, 1), (⟨3, 2, 8, [4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨0, 2, 1, []⟩, 9), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 24 [(⟨0, 0, 1, []⟩, 16), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1), (⟨2, 0, 2, [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4]⟩, 3)], .strict ⟨1, 0, 0, [4, 4]⟩],
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨0, 2, 1, []⟩, 8), (⟨4, 0, 0, [4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 12), (⟨3, 2, 4, [4, 4, 4, 4, 4, 4, 4]⟩, 1), (⟨3, 2, 8, [4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨0, 2, 1, []⟩, 9), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 24 [(⟨0, 0, 1, []⟩, 16), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1), (⟨2, 0, 2, [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4]⟩, 3)], .strict ⟨1, 0, 0, [4, 4]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨0, 2, 1, []⟩, 7), (⟨4, 0, 0, [4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 12), (⟨3, 2, 4, [4, 4, 4, 4, 4, 4, 4]⟩, 1), (⟨3, 2, 8, [4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨0, 2, 1, []⟩, 9), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 24 [(⟨0, 0, 1, []⟩, 16), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1), (⟨2, 0, 2, [2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4]⟩, 3)], .strict ⟨1, 0, 0, [4, 4]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t7) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t8) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[2]` pass. -/
theorem node27_9_n10 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[2]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[2, 3]] ++ ([[2, 4]] ++ ([[2, 5], [2, 6], [2, 7], [2, 8], [2, 9], [2, 10]] ++ ([[2, 11], [2, 12], [2, 13], [2, 14], [2, 15], [2, 16], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22]] ++ ([[2, 23], [2, 24], [2, 25], [2, 26]] ++ [])))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 2, 1, []⟩, 1)], .strict ⟨1, 0, 0, [2, 2]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t6) <|
     Kernel.passes_tsupports_append node27_9_n11 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t9) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t10) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t11) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[3]` pass. -/
theorem node27_9_n9 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[3]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[3, 4], [3, 5], [3, 6], [3, 7]] ++ ([[3, 8], [3, 9], [3, 10], [3, 11], [3, 12], [3, 13], [3, 14], [3, 15], [3, 16], [3, 17], [3, 18], [3, 19], [3, 20], [3, 21], [3, 22], [3, 23], [3, 24], [3, 25], [3, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t12) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t13) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[4]` pass. -/
theorem node27_9_n8 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[4]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[4, 5], [4, 6], [4, 7]] ++ ([[4, 8], [4, 9]] ++ ([[4, 10], [4, 11], [4, 12], [4, 13], [4, 14], [4, 15], [4, 16], [4, 17], [4, 18], [4, 19]] ++ ([[4, 20], [4, 21], [4, 22], [4, 23], [4, 24], [4, 25], [4, 26]] ++ []))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 4, 1, []⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨4, 0, 0, [4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [4, 4, 4, 4, 4, 4, 4, 4, 4]⟩, 1)], .strict ⟨1, 0, 0, [4, 4]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t14) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t15) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t16) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t17) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[5, 10]` pass. -/
theorem node27_9_n7 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 25 [[5, 10]]) :=
  Kernel.passes_tsupports_children (fuel := 24)
    (L := [[5, 10, 11], [5, 10, 12], [5, 10, 13], [5, 10, 14], [5, 10, 15], [5, 10, 16], [5, 10, 17], [5, 10, 18], [5, 10, 19], [5, 10, 20], [5, 10, 21], [5, 10, 22], [5, 10, 23], [5, 10, 24]] ++ ([[5, 10, 25], [5, 10, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1), (⟨0, 10, 1, []⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 12), (⟨3, 5, 4, [10, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨3, 5, 8, [10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨0, 5, 1, []⟩, 9), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 24 [(⟨0, 0, 1, []⟩, 16), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨2, 0, 2, [5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10]⟩, 3)], .strict ⟨1, 0, 0, [10, 10]⟩],
  [.dual 8 [(⟨0, 0, 1, []⟩, 8), (⟨0, 5, 1, []⟩, 8), (⟨4, 0, 0, [10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 12), (⟨3, 5, 4, [10, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨3, 5, 8, [10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨0, 5, 1, []⟩, 9), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 24 [(⟨0, 0, 1, []⟩, 16), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨2, 0, 2, [5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10]⟩, 3)], .strict ⟨1, 0, 0, [10, 10]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨0, 5, 1, []⟩, 7), (⟨4, 0, 0, [10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 12 [(⟨0, 0, 1, []⟩, 12), (⟨3, 5, 4, [10, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨3, 5, 8, [10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨0, 5, 1, []⟩, 9), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 24 [(⟨0, 0, 1, []⟩, 16), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1), (⟨2, 0, 2, [5, 5, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10]⟩, 3)], .strict ⟨1, 0, 0, [10, 10]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t20) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t21) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[5]` pass. -/
theorem node27_9_n6 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[5]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[5, 6], [5, 7]] ++ ([[5, 8], [5, 9]] ++ ([[5, 10]] ++ ([[5, 11], [5, 12], [5, 13], [5, 14], [5, 15], [5, 16], [5, 17], [5, 18]] ++ ([[5, 19], [5, 20], [5, 21], [5, 22], [5, 23], [5, 24], [5, 25], [5, 26]] ++ [])))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 5, 1, []⟩, 1)], .strict ⟨1, 0, 0, [5, 5]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t18) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t19) <|
     Kernel.passes_tsupports_append node27_9_n7 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t22) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t23) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[6]` pass. -/
theorem node27_9_n5 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[6]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[6, 7], [6, 8], [6, 9], [6, 10]] ++ ([[6, 11], [6, 12], [6, 13], [6, 14], [6, 15]] ++ ([[6, 16], [6, 17], [6, 18], [6, 19], [6, 20], [6, 21], [6, 22], [6, 23], [6, 24], [6, 25], [6, 26]] ++ [])))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 6 [(⟨0, 0, 1, []⟩, 6), (⟨4, 0, 0, [6, 6, 6, 6, 6, 6]⟩, 1)], .strict ⟨1, 0, 0, [6, 6]⟩, .dual 2 [(⟨2, 0, 2, [6, 6, 6, 6, 6, 6]⟩, 1)], .strict ⟨1, 0, 0, [6, 6]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t24) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t25) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t26) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[7]` pass. -/
theorem node27_9_n4 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[7]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[7, 8], [7, 9]] ++ ([[7, 10], [7, 11], [7, 12], [7, 13]] ++ ([[7, 14], [7, 15], [7, 16], [7, 17], [7, 18], [7, 19], [7, 20], [7, 21], [7, 22], [7, 23], [7, 24], [7, 25], [7, 26]] ++ [])))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [7, 7, 7, 7, 7, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨4, 0, 0, [7, 7, 7, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [7, 7, 7, 7, 7, 7, 7, 7, 7]⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t27) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t28) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t29) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[8]` pass. -/
theorem node27_9_n3 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[8]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[8, 9], [8, 10], [8, 11], [8, 12], [8, 13], [8, 14]] ++ ([[8, 15], [8, 16], [8, 17], [8, 18], [8, 19], [8, 20], [8, 21], [8, 22], [8, 23], [8, 24], [8, 25], [8, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 8, 1, []⟩, 1)], .strict ⟨1, 0, 0, [8, 8]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t30) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t31) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[10]` pass. -/
theorem node27_9_n2 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[10]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[10, 11], [10, 12], [10, 13], [10, 14], [10, 15], [10, 16], [10, 17], [10, 18], [10, 19], [10, 20], [10, 21], [10, 22]] ++ ([[10, 23], [10, 24], [10, 25], [10, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 10, 1, []⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩],
  [.dual 7 [(⟨0, 0, 1, []⟩, 7), (⟨4, 0, 0, [10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩, .dual 9 [(⟨0, 0, 1, []⟩, 7), (⟨2, 0, 2, [10, 10, 10, 10, 10, 10, 10, 10, 10]⟩, 1)], .strict ⟨1, 0, 0, [10, 10]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t33) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t34) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[11]` pass. -/
theorem node27_9_n1 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 26 [[11]]) :=
  Kernel.passes_tsupports_children (fuel := 25)
    (L := [[11, 12], [11, 13], [11, 14], [11, 15], [11, 16], [11, 17], [11, 18], [11, 19], [11, 20], [11, 21], [11, 22], [11, 23], [11, 24]] ++ ([[11, 25], [11, 26]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩],
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 11, 1, []⟩, 1)], .strict ⟨1, 0, 0, [11, 11]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t35) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t36) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[]` pass. -/
theorem node27_9_n0 :
    Kernel.Passes 27 9 4 false 9 112 1 56
      (Kernel.tsupports 27 9 4 false true 27 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 26)
    (L := [[1]] ++ ([[2]] ++ ([[3]] ++ ([[4]] ++ ([[5]] ++ ([[6]] ++ ([[7]] ++ ([[8]] ++ ([[9]] ++ ([[10]] ++ ([[11]] ++ ([[12], [13], [14]] ++ ([[15], [16]] ++ ([[17], [18], [19], [20], [21], [22], [23], [24], [25], [26]] ++ []))))))))))))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node27_9_n12 <|
     Kernel.passes_tsupports_append node27_9_n10 <|
     Kernel.passes_tsupports_append node27_9_n9 <|
     Kernel.passes_tsupports_append node27_9_n8 <|
     Kernel.passes_tsupports_append node27_9_n6 <|
     Kernel.passes_tsupports_append node27_9_n5 <|
     Kernel.passes_tsupports_append node27_9_n4 <|
     Kernel.passes_tsupports_append node27_9_n3 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t32) <|
     Kernel.passes_tsupports_append node27_9_n2 <|
     Kernel.passes_tsupports_append node27_9_n1 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t37) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t38) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece27_9_t39) <|
      Kernel.passes_tsupports_nil)

/-- Order 27 and target 9 pass the check with some certificates. -/
theorem check27_9 :
    ∃ certs, Kernel.check 27 9 4 false 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := true) (by decide)
    node27_9_n0

end Erdos361.Certificates.LowBandsDense.Band6Shifted
