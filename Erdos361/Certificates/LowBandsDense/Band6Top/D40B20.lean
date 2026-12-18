module

public import Erdos361.Certificates.LowBandsDense.TreeSound
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T0
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T1
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T2
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T3
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T4
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T5
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T6
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T7
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T8
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T9
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T10
public import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20.T11

/-! # Band-six top supports, order 40, target 20, joined from 12 pieces and 3 nodes (generated) -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band6Top

/-- The supports grown from `[1]` pass. -/
theorem node40_20_n2 :
    Kernel.Passes 40 20 6 true 9 112 1 56
      (Kernel.tsupports 40 20 6 true false 39 [[1]]) :=
  Kernel.passes_tsupports_children (fuel := 38)
    (L := [[1, 2], [1, 3], [1, 7], [1, 11]] ++ ([[1, 13], [1, 14], [1, 21], [1, 22], [1, 23], [1, 24], [1, 26], [1, 27], [1, 31], [1, 32], [1, 34], [1, 37], [1, 38], [1, 39]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 1, 1, []⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 1, 1, []⟩, 1)], .strict ⟨1, 0, 0, [1, 1]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t0) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t1) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[7]` pass. -/
theorem node40_20_n1 :
    Kernel.Passes 40 20 6 true 9 112 1 56
      (Kernel.tsupports 40 20 6 true false 39 [[7]]) :=
  Kernel.passes_tsupports_children (fuel := 38)
    (L := [[7, 8], [7, 9], [7, 11], [7, 14], [7, 17], [7, 18], [7, 19]] ++ ([[7, 21], [7, 22], [7, 24], [7, 26], [7, 27], [7, 29], [7, 33], [7, 34], [7, 37], [7, 38]] ++ []))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩, .dual 1 [(⟨0, 0, 1, []⟩, 1), (⟨0, 7, 1, []⟩, 1)], .strict ⟨1, 0, 0, [7, 7]⟩]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t5) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t6) <|
      Kernel.passes_tsupports_nil)

/-- The supports grown from `[]` pass. -/
theorem node40_20_n0 :
    Kernel.Passes 40 20 6 true 9 112 1 56
      (Kernel.tsupports 40 20 6 true false 40 [[]]) :=
  Kernel.passes_tsupports_children (fuel := 39)
    (L := [[1]] ++ ([[2]] ++ ([[3]] ++ ([[6]] ++ ([[7]] ++ ([[8], [9]] ++ ([[11]] ++ ([[13], [14], [16]] ++ ([[17], [18], [19], [21], [22], [23], [24]] ++ ([[26], [27], [29], [31], [32], [33], [34], [37], [38], [39]] ++ []))))))))))
    (by decide +kernel)
    (Kernel.passes_of_checkAll (certs := [
  [.dual 1 [(⟨0, 0, 1, []⟩, 1)], .dual 1 [(⟨0, 0, 1, []⟩, 1)]]
      ]) (by decide +kernel))
    (Kernel.passes_tsupports_append node40_20_n2 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t2) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t3) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t4) <|
     Kernel.passes_tsupports_append node40_20_n1 <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t7) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t8) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t9) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t10) <|
     Kernel.passes_tsupports_append (Kernel.passes_of_checkAll piece40_20_t11) <|
      Kernel.passes_tsupports_nil)

/-- Order 40 and target 20 pass the check with some certificates. -/
theorem check40_20 :
    ∃ certs, Kernel.check 40 20 6 true 9 112 1 56 certs = true :=
  Kernel.exists_check_of_passes (prune := false) (by decide)
    node40_20_n0

end Erdos361.Certificates.LowBandsDense.Band6Top
