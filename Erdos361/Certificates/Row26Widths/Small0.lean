module

public import Erdos361.Certificates.Row26Widths.Settings

/-! # Row 26 width certificates, small minima, orders 13, 16, 17, 18, 19, 23, 24, 26, 29, 32, 36, 38, 41 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- The small-minimum certificate of the core `[0, 2, 3, 4]` with target `1`. -/
def small13_0 : CoreCert :=
  ⟨1, [0, 2, 3, 4], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 7 none), (3, .packing (some (2, 2))),
       (4, .packing (some (3, 1))), (5, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small13_0` passes. -/
theorem small13_0_ok : coreOK (smallSetting 13) start finish small13_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 3, 5]` with target `1`. -/
def small13_1 : CoreCert :=
  ⟨1, [0, 2, 3, 5], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))),
       (5, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small13_1` passes. -/
theorem small13_1_ok : coreOK (smallSetting 13) start finish small13_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 8]` with target `1`. -/
def small13_2 : CoreCert :=
  ⟨1, [0, 2, 5, 8], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 1))), (3, .packing (some (2, 1))),
       (5, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small13_2` passes. -/
theorem small13_2_ok : coreOK (smallSetting 13) start finish small13_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 10]` with target `1`. -/
def small13_3 : CoreCert :=
  ⟨1, [0, 3, 5, 10], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))),
       (5, .symmetric 8 none), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small13_3` passes. -/
theorem small13_3_ok : coreOK (smallSetting 13) start finish small13_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 10]` with target `1`. -/
def small13_4 : CoreCert :=
  ⟨1, [0, 5, 6, 10], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 2))), (6, .packing (some (2, 2))),
       (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small13_4` passes. -/
theorem small13_4_ok : coreOK (smallSetting 13) start finish small13_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 12]` with target `1`. -/
def small13_5 : CoreCert :=
  ⟨1, [0, 5, 6, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))),
       (6, .symmetric 11 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))),
       (12, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .symmetric 11 none),
       (12, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (6, .symmetric 11 none),
       (12, .packing (some (4, 1)))], some ⟨[5, 5, 12], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small13_5` passes. -/
theorem small13_5_ok : coreOK (smallSetting 13) start finish small13_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 8, 10]` with target `1`. -/
def small13_6 : CoreCert :=
  ⟨1, [0, 5, 8, 10], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 1))), (3, .packing (some (2, 1))),
       (5, .symmetric 8 none), (8, .symmetric 5 (some (4, 1))),
       (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small13_6` passes. -/
theorem small13_6_ok : coreOK (smallSetting 13) start finish small13_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 8, 12]` with target `1`. -/
def small13_7 : CoreCert :=
  ⟨1, [0, 5, 8, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))),
       (8, .symmetric 5 (some (4, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small13_7` passes. -/
theorem small13_7_ok : coreOK (smallSetting 13) start finish small13_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 6, 10, 12]` with target `1`. -/
def small13_8 : CoreCert :=
  ⟨1, [0, 6, 10, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .packing (some (5, 1))),
       (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small13_8` passes. -/
theorem small13_8_ok : coreOK (smallSetting 13) start finish small13_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 8, 10, 12]` with target `1`. -/
def small13_9 : CoreCert :=
  ⟨1, [0, 8, 10, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .symmetric 5 (some (4, 1))),
       (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small13_9` passes. -/
theorem small13_9_ok : coreOK (smallSetting 13) start finish small13_9 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 6, 11]` with target `4`. -/
def small16_0 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (6, .symmetric 6 (some (5, 1))),
       (7, .packing (some (2, 1))), (11, .symmetric 12 none),
       (12, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_0` passes. -/
theorem small16_0_ok : coreOK (smallSetting 16) start finish small16_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 7, 9]` with target `4`. -/
def small16_1 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 9], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))),
       (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_1` passes. -/
theorem small16_1_ok : coreOK (smallSetting 16) start finish small16_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 7, 11]` with target `4`. -/
def small16_2 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))),
       (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_2` passes. -/
theorem small16_2_ok : coreOK (smallSetting 16) start finish small16_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 13]` with target `4`. -/
def small16_3 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_3` passes. -/
theorem small16_3_ok : coreOK (smallSetting 16) start finish small16_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 11, 13]` with target `4`. -/
def small16_4 : CoreCert :=
  ⟨4, [0, 1, 5, 11, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_4` passes. -/
theorem small16_4_ok : coreOK (smallSetting 16) start finish small16_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 7, 8, 15]` with target `4`. -/
def small16_5 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (2, 2))),
       (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_5` passes. -/
theorem small16_5_ok : coreOK (smallSetting 16) start finish small16_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 7, 9, 14]` with target `4`. -/
def small16_6 : CoreCert :=
  ⟨4, [0, 1, 7, 9, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (5, 1))), (9, .symmetric 4 (some (3, 1))),
       (14, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_6` passes. -/
theorem small16_6_ok : coreOK (smallSetting 16) start finish small16_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 7, 11, 15]` with target `4`. -/
def small16_7 : CoreCert :=
  ⟨4, [0, 1, 7, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (11, .packing (some (2, 2))),
       (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_7` passes. -/
theorem small16_7_ok : coreOK (smallSetting 16) start finish small16_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 9, 13, 15]` with target `4`. -/
def small16_8 : CoreCert :=
  ⟨4, [0, 1, 9, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_8` passes. -/
theorem small16_8_ok : coreOK (smallSetting 16) start finish small16_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 9, 14, 15]` with target `4`. -/
def small16_9 : CoreCert :=
  ⟨4, [0, 1, 9, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))),
       (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_9` passes. -/
theorem small16_9_ok : coreOK (smallSetting 16) start finish small16_9 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 11, 13, 15]` with target `4`. -/
def small16_10 : CoreCert :=
  ⟨4, [0, 1, 11, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_10` passes. -/
theorem small16_10_ok : coreOK (smallSetting 16) start finish small16_10 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 13, 14, 15]` with target `4`. -/
def small16_11 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (11, .packing (some (2, 1))), (12, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1))), (14, .symmetric 6 (some (5, 1))),
       (15, .symmetric 12 none)], none, 1, false⟩]]⟩

/-- The certificate `small16_11` passes. -/
theorem small16_11_ok : coreOK (smallSetting 16) start finish small16_11 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 6, 13]` with target `4`. -/
def small16_12 : CoreCert :=
  ⟨4, [0, 3, 5, 6, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (5, 1))),
       (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_12` passes. -/
theorem small16_12_ok : coreOK (smallSetting 16) start finish small16_12 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 7, 9]` with target `4`. -/
def small16_13 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 9], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))),
       (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))),
       (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_13` passes. -/
theorem small16_13_ok : coreOK (smallSetting 16) start finish small16_13 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 7, 11]` with target `4`. -/
def small16_14 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))),
       (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_14` passes. -/
theorem small16_14_ok : coreOK (smallSetting 16) start finish small16_14 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 8, 11]` with target `4`. -/
def small16_15 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))),
       (13, .symmetric 4 (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_15` passes. -/
theorem small16_15_ok : coreOK (smallSetting 16) start finish small16_15 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 9, 13]` with target `4`. -/
def small16_16 : CoreCert :=
  ⟨4, [0, 3, 5, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))),
       (5, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_16` passes. -/
theorem small16_16_ok : coreOK (smallSetting 16) start finish small16_16 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 9, 13]` with target `4`. -/
def small16_17 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 12 none), (6, .symmetric 6 (some (5, 1))),
       (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_17` passes. -/
theorem small16_17_ok : coreOK (smallSetting 16) start finish small16_17 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 9, 15]` with target `4`. -/
def small16_18 : CoreCert :=
  ⟨4, [0, 3, 7, 9, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))),
       (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_18` passes. -/
theorem small16_18_ok : coreOK (smallSetting 16) start finish small16_18 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 8, 11, 13]` with target `4`. -/
def small16_19 : CoreCert :=
  ⟨4, [0, 3, 8, 11, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (2, 2))), (8, .packing none), (11, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_19` passes. -/
theorem small16_19_ok : coreOK (smallSetting 16) start finish small16_19 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 9, 13, 15]` with target `4`. -/
def small16_20 : CoreCert :=
  ⟨4, [0, 3, 9, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))),
       (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_20` passes. -/
theorem small16_20_ok : coreOK (smallSetting 16) start finish small16_20 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 11, 13, 15]` with target `4`. -/
def small16_21 : CoreCert :=
  ⟨4, [0, 3, 11, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_21` passes. -/
theorem small16_21_ok : coreOK (smallSetting 16) start finish small16_21 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 11, 13]` with target `4`. -/
def small16_22 : CoreCert :=
  ⟨4, [0, 5, 6, 11, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))),
       (6, .packing (some (2, 2))), (11, .packing (some (5, 1))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_22` passes. -/
theorem small16_22_ok : coreOK (smallSetting 16) start finish small16_22 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 14]` with target `4`. -/
def small16_23 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 1))),
       (5, .symmetric 4 (some (3, 1))), (7, .symmetric 12 none), (9, .symmetric 4 (some (3, 1))),
       (12, .packing (some (3, 1))), (14, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_23` passes. -/
theorem small16_23_ok : coreOK (smallSetting 16) start finish small16_23 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 7, 8, 9, 15]` with target `4`. -/
def small16_24 : CoreCert :=
  ⟨4, [0, 7, 8, 9, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (2, 2))),
       (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))),
       (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_24` passes. -/
theorem small16_24_ok : coreOK (smallSetting 16) start finish small16_24 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 9, 10]` with target `8`. -/
def small16_25 : CoreCert :=
  ⟨8, [0, 1, 2, 9, 10], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 8 none), (2, .symmetric 4 (some (3, 1))),
       (3, .packing (some (2, 1))), (9, .symmetric 8 none), (10, .symmetric 4 (some (3, 1))),
       (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_25` passes. -/
theorem small16_25_ok : coreOK (smallSetting 16) start finish small16_25 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 13, 15]` with target `8`. -/
def small16_26 : CoreCert :=
  ⟨8, [0, 1, 2, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 8 none), (2, .symmetric 4 (some (3, 1))),
       (3, .packing (some (2, 1))), (13, .packing (some (3, 1))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_26` passes. -/
theorem small16_26_ok : coreOK (smallSetting 16) start finish small16_26 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 14, 15]` with target `8`. -/
def small16_27 : CoreCert :=
  ⟨8, [0, 1, 2, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 8 none), (2, .symmetric 4 (some (3, 1))),
       (3, .packing (some (2, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))),
       (15, .symmetric 8 none)], none, 1, false⟩]]⟩

/-- The certificate `small16_27` passes. -/
theorem small16_27_ok : coreOK (smallSetting 16) start finish small16_27 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 9, 10]` with target `8`. -/
def small16_28 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 10], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))),
       (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_28` passes. -/
theorem small16_28_ok : coreOK (smallSetting 16) start finish small16_28 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 9, 11]` with target `8`. -/
def small16_29 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))),
       (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_29` passes. -/
theorem small16_29_ok : coreOK (smallSetting 16) start finish small16_29 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 9, 13]` with target `8`. -/
def small16_30 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))),
       (9, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_30` passes. -/
theorem small16_30_ok : coreOK (smallSetting 16) start finish small16_30 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 11, 14]` with target `8`. -/
def small16_31 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))),
       (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_31` passes. -/
theorem small16_31_ok : coreOK (smallSetting 16) start finish small16_31 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 11, 15]` with target `8`. -/
def small16_32 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))),
       (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_32` passes. -/
theorem small16_32_ok : coreOK (smallSetting 16) start finish small16_32 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 13, 15]` with target `8`. -/
def small16_33 : CoreCert :=
  ⟨8, [0, 1, 3, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))),
       (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_33` passes. -/
theorem small16_33_ok : coreOK (smallSetting 16) start finish small16_33 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 3, 14, 15]` with target `8`. -/
def small16_34 : CoreCert :=
  ⟨8, [0, 1, 3, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))),
       (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))),
       (15, .symmetric 8 none)], none, 1, false⟩]]⟩

/-- The certificate `small16_34` passes. -/
theorem small16_34_ok : coreOK (smallSetting 16) start finish small16_34 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 11]` with target `8`. -/
def small16_35 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))),
       (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_35` passes. -/
theorem small16_35_ok : coreOK (smallSetting 16) start finish small16_35 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 13]` with target `8`. -/
def small16_36 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (4, .packing (some (2, 1))),
       (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .packing (some (2, 1))),
       (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_36` passes. -/
theorem small16_36_ok : coreOK (smallSetting 16) start finish small16_36 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 10, 11]` with target `8`. -/
def small16_37 : CoreCert :=
  ⟨8, [0, 1, 5, 10, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (5, .symmetric 8 none),
       (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))),
       (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_37` passes. -/
theorem small16_37_ok : coreOK (smallSetting 16) start finish small16_37 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 11, 15]` with target `8`. -/
def small16_38 : CoreCert :=
  ⟨8, [0, 1, 5, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))),
       (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_38` passes. -/
theorem small16_38_ok : coreOK (smallSetting 16) start finish small16_38 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 13, 15]` with target `8`. -/
def small16_39 : CoreCert :=
  ⟨8, [0, 1, 5, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))),
       (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_39` passes. -/
theorem small16_39_ok : coreOK (smallSetting 16) start finish small16_39 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 9, 10, 11]` with target `8`. -/
def small16_40 : CoreCert :=
  ⟨8, [0, 1, 9, 10, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (9, .packing (some (2, 2))),
       (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_40` passes. -/
theorem small16_40_ok : coreOK (smallSetting 16) start finish small16_40 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 7, 9]` with target `8`. -/
def small16_41 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))),
       (5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 8 none),
       (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_41` passes. -/
theorem small16_41_ok : coreOK (smallSetting 16) start finish small16_41 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 7, 13]` with target `8`. -/
def small16_42 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))),
       (5, .packing (some (2, 2))), (7, .packing (some (2, 2))),
       (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_42` passes. -/
theorem small16_42_ok : coreOK (smallSetting 16) start finish small16_42 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 10, 13]` with target `8`. -/
def small16_43 : CoreCert :=
  ⟨8, [0, 2, 5, 10, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))), (5, .symmetric 8 none),
       (7, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 none),
       (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_43` passes. -/
theorem small16_43_ok : coreOK (smallSetting 16) start finish small16_43 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 13, 15]` with target `8`. -/
def small16_44 : CoreCert :=
  ⟨8, [0, 2, 5, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))),
       (5, .packing (some (2, 2))), (13, .packing (some (2, 2))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_44` passes. -/
theorem small16_44_ok : coreOK (smallSetting 16) start finish small16_44 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 9, 14]` with target `8`. -/
def small16_45 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))),
       (5, .packing (some (2, 1))), (7, .symmetric 8 none), (9, .symmetric 8 none),
       (11, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_45` passes. -/
theorem small16_45_ok : coreOK (smallSetting 16) start finish small16_45 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 7, 13]` with target `8`. -/
def small16_46 : CoreCert :=
  ⟨8, [0, 3, 6, 7, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 8 none), (6, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (9, .packing (some (2, 1))),
       (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_46` passes. -/
theorem small16_46_ok : coreOK (smallSetting 16) start finish small16_46 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 10, 13]` with target `8`. -/
def small16_47 : CoreCert :=
  ⟨8, [0, 3, 6, 10, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 8 none), (6, .symmetric 4 (some (3, 1))),
       (7, .packing (some (2, 1))), (9, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))),
       (13, .symmetric 8 none)], none, 1, false⟩]]⟩

/-- The certificate `small16_47` passes. -/
theorem small16_47_ok : coreOK (smallSetting 16) start finish small16_47 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 11, 14]` with target `8`. -/
def small16_48 : CoreCert :=
  ⟨8, [0, 3, 6, 11, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 1))), (3, .symmetric 8 none),
       (6, .symmetric 4 (some (3, 1))), (9, .packing (some (2, 1))), (11, .symmetric 8 none),
       (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_48` passes. -/
theorem small16_48_ok : coreOK (smallSetting 16) start finish small16_48 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 9, 11]` with target `8`. -/
def small16_49 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))),
       (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_49` passes. -/
theorem small16_49_ok : coreOK (smallSetting 16) start finish small16_49 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 9, 13]` with target `8`. -/
def small16_50 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_50` passes. -/
theorem small16_50_ok : coreOK (smallSetting 16) start finish small16_50 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 11, 15]` with target `8`. -/
def small16_51 : CoreCert :=
  ⟨8, [0, 3, 7, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (4, .packing (some (2, 1))),
       (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 1))),
       (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_51` passes. -/
theorem small16_51_ok : coreOK (smallSetting 16) start finish small16_51 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 13, 15]` with target `8`. -/
def small16_52 : CoreCert :=
  ⟨8, [0, 3, 7, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_52` passes. -/
theorem small16_52_ok : coreOK (smallSetting 16) start finish small16_52 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 9, 10, 13]` with target `8`. -/
def small16_53 : CoreCert :=
  ⟨8, [0, 3, 9, 10, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))), (7, .packing (some (2, 1))),
       (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))),
       (13, .symmetric 8 none)], none, 1, false⟩]]⟩

/-- The certificate `small16_53` passes. -/
theorem small16_53_ok : coreOK (smallSetting 16) start finish small16_53 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 9, 11, 14]` with target `8`. -/
def small16_54 : CoreCert :=
  ⟨8, [0, 3, 9, 11, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))), (9, .packing (some (2, 2))),
       (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_54` passes. -/
theorem small16_54_ok : coreOK (smallSetting 16) start finish small16_54 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 7, 15]` with target `8`. -/
def small16_55 : CoreCert :=
  ⟨8, [0, 5, 6, 7, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (2, 2))),
       (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_55` passes. -/
theorem small16_55_ok : coreOK (smallSetting 16) start finish small16_55 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 10, 11]` with target `8`. -/
def small16_56 : CoreCert :=
  ⟨8, [0, 5, 6, 10, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 1))), (5, .symmetric 8 none),
       (6, .symmetric 4 (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 8 none),
       (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_56` passes. -/
theorem small16_56_ok : coreOK (smallSetting 16) start finish small16_56 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 11, 15]` with target `8`. -/
def small16_57 : CoreCert :=
  ⟨8, [0, 5, 6, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 1))), (5, .packing (some (2, 2))),
       (6, .symmetric 4 (some (3, 1))), (11, .symmetric 8 none),
       (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_57` passes. -/
theorem small16_57_ok : coreOK (smallSetting 16) start finish small16_57 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 11]` with target `8`. -/
def small16_58 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))),
       (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_58` passes. -/
theorem small16_58_ok : coreOK (smallSetting 16) start finish small16_58 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 13]` with target `8`. -/
def small16_59 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))),
       (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_59` passes. -/
theorem small16_59_ok : coreOK (smallSetting 16) start finish small16_59 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 11, 15]` with target `8`. -/
def small16_60 : CoreCert :=
  ⟨8, [0, 5, 7, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))),
       (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_60` passes. -/
theorem small16_60_ok : coreOK (smallSetting 16) start finish small16_60 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 13, 15]` with target `8`. -/
def small16_61 : CoreCert :=
  ⟨8, [0, 5, 7, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))),
       (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_61` passes. -/
theorem small16_61_ok : coreOK (smallSetting 16) start finish small16_61 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 6, 7, 13, 15]` with target `8`. -/
def small16_62 : CoreCert :=
  ⟨8, [0, 6, 7, 13, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .symmetric 4 (some (3, 1))),
       (7, .packing (some (2, 2))), (13, .packing (some (2, 2))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small16_62` passes. -/
theorem small16_62_ok : coreOK (smallSetting 16) start finish small16_62 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 6, 7, 14, 15]` with target `8`. -/
def small16_63 : CoreCert :=
  ⟨8, [0, 6, 7, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (2, 1))),
       (6, .symmetric 4 (some (3, 1))), (7, .symmetric 8 none), (13, .packing (some (2, 1))),
       (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 none)], none, 1, false⟩]]⟩

/-- The certificate `small16_63` passes. -/
theorem small16_63_ok : coreOK (smallSetting 16) start finish small16_63 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 7, 9, 11, 14]` with target `8`. -/
def small16_64 : CoreCert :=
  ⟨8, [0, 7, 9, 11, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (2, 1))), (7, .symmetric 8 none),
       (9, .packing (some (2, 2))), (11, .packing (some (3, 1))),
       (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small16_64` passes. -/
theorem small16_64_ok : coreOK (smallSetting 16) start finish small16_64 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 13, 14, 15, 16]` with target `4`. -/
def small17_0 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (5, 1))),
       (16, .symmetric 13 none)], none, 1, false⟩]]⟩

/-- The certificate `small17_0` passes. -/
theorem small17_0_ok : coreOK (smallSetting 17) start finish small17_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 14, 15, 16]` with target `7`. -/
def small17_1 : CoreCert :=
  ⟨7, [0, 1, 2, 14, 15, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (16, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (15, .symmetric 5 (some (4, 1))), (16, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (14, .packing (some (3, 1))),
       (15, .symmetric 5 (some (4, 1))), (16, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1))),
       (16, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1))),
       (16, .symmetric 10 none)], some ⟨[1, 2, 2], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small17_1` passes. -/
theorem small17_1_ok : coreOK (smallSetting 17) start finish small17_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 15, 16]` with target `10`. -/
def small17_2 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 15, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (16, .symmetric 7 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (15, .packing (some (3, 1))), (16, .symmetric 7 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (3, .packing (some (3, 1))),
       (15, .packing (some (3, 1))), (16, .symmetric 7 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (15, .packing (some (3, 1))),
       (16, .symmetric 7 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (15, .packing (some (3, 1))),
       (16, .symmetric 7 none)], some ⟨[1, 3, 3], false, 1⟩, 1, true⟩]]⟩

/-- The certificate `small17_2` passes. -/
theorem small17_2_ok : coreOK (smallSetting 17) start finish small17_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 16]` with target `13`. -/
def small17_3 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 13 none), (2, .packing (some (5, 1))),
       (3, .packing (some (3, 1))), (4, .packing (some (3, 1))),
       (16, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small17_3` passes. -/
theorem small17_3_ok : coreOK (smallSetting 17) start finish small17_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 9, 10, 11, 17]` with target `6`. -/
def small18_0 : CoreCert :=
  ⟨6, [0, 1, 9, 10, 11, 17], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (9, .packing (some (1, 3))),
       (10, .packing (some (2, 2))), (11, .packing (some (3, 1))),
       (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small18_0` passes. -/
theorem small18_0_ok : coreOK (smallSetting 18) start finish small18_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 4, 5, 9, 13, 17]` with target `6`. -/
def small18_1 : CoreCert :=
  ⟨6, [0, 4, 5, 9, 13, 17], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (9, .packing (some (1, 3))), (13, .packing (some (2, 2))),
       (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small18_1` passes. -/
theorem small18_1_ok : coreOK (smallSetting 18) start finish small18_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 11, 16]` with target `6`. -/
def small18_2 : CoreCert :=
  ⟨6, [0, 5, 7, 9, 11, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))),
       (9, .packing (some (1, 3))), (11, .packing (some (3, 1))),
       (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small18_2` passes. -/
theorem small18_2_ok : coreOK (smallSetting 18) start finish small18_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 3, 4, 5, 6]` with target `1`. -/
def small19_0 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 6], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (3, .packing (some (5, 1))),
       (4, .symmetric 5 (some (4, 1))), (5, .symmetric 4 (some (3, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_0` passes. -/
theorem small19_0_ok : coreOK (smallSetting 19) start finish small19_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 3, 4, 5, 7]` with target `1`. -/
def small19_1 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 7], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 2))), (3, .packing (some (2, 2))),
       (4, .symmetric 5 (some (4, 1))), (5, .symmetric 4 (some (3, 1))),
       (7, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_1` passes. -/
theorem small19_1_ok : coreOK (smallSetting 19) start finish small19_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 3, 5, 8, 11]` with target `1`. -/
def small19_2 : CoreCert :=
  ⟨1, [0, 2, 3, 5, 8, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))),
       (11, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- The certificate `small19_2` passes. -/
theorem small19_2_ok : coreOK (smallSetting 19) start finish small19_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 4, 6, 11, 15]` with target `1`. -/
def small19_3 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (4, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_3` passes. -/
theorem small19_3_ok : coreOK (smallSetting 19) start finish small19_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 7, 12, 14]` with target `1`. -/
def small19_4 : CoreCert :=
  ⟨1, [0, 2, 5, 7, 12, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (7, .symmetric 11 none), (9, .packing (some (2, 1))),
       (12, .symmetric 8 none), (14, .packing (some (4, 1))),
       (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_4` passes. -/
theorem small19_4_ok : coreOK (smallSetting 19) start finish small19_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 8, 14, 15]` with target `1`. -/
def small19_5 : CoreCert :=
  ⟨1, [0, 2, 7, 8, 14, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 1))), (7, .packing (some (4, 2))),
       (8, .packing (some (3, 1))), (14, .packing (some (2, 2))),
       (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_5` passes. -/
theorem small19_5_ok : coreOK (smallSetting 19) start finish small19_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 12, 14, 17]` with target `1`. -/
def small19_6 : CoreCert :=
  ⟨1, [0, 2, 7, 12, 14, 17], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 1))), (7, .symmetric 11 none),
       (9, .packing (some (2, 1))), (12, .packing (some (2, 2))), (14, .packing (some (4, 1))),
       (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_6` passes. -/
theorem small19_6_ok : coreOK (smallSetting 19) start finish small19_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 4, 7, 11, 15]` with target `1`. -/
def small19_7 : CoreCert :=
  ⟨1, [0, 3, 4, 7, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (4, .symmetric 5 (some (4, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 1))),
       (11, .symmetric 7 none), (15, .symmetric 14 none),
       (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_7` passes. -/
theorem small19_7_ok : coreOK (smallSetting 19) start finish small19_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 8, 11, 16]` with target `1`. -/
def small19_8 : CoreCert :=
  ⟨1, [0, 3, 5, 8, 11, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .symmetric 12 none), (11, .symmetric 7 none),
       (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_8` passes. -/
theorem small19_8_ok : coreOK (smallSetting 19) start finish small19_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 9, 12, 16]` with target `1`. -/
def small19_9 : CoreCert :=
  ⟨1, [0, 3, 6, 9, 12, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))),
       (9, .packing (some (3, 1))), (12, .packing (some (3, 1))),
       (13, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))),
       (9, .packing (some (3, 1))), (12, .packing (some (3, 1))),
       (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))),
       (9, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (9, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .packing (some (5, 1))), (9, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))),
       (9, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (16, .symmetric 6 (some (5, 1)))], some ⟨[3, 12], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small19_9` passes. -/
theorem small19_9_ok : coreOK (smallSetting 19) start finish small19_9 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 8, 11, 15]` with target `1`. -/
def small19_10 : CoreCert :=
  ⟨1, [0, 3, 7, 8, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (2, 2))),
       (8, .packing (some (3, 1))), (11, .symmetric 7 none), (15, .packing (some (1, 3))),
       (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_10` passes. -/
theorem small19_10_ok : coreOK (smallSetting 19) start finish small19_10 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 4, 5, 9, 14, 18]` with target `1`. -/
def small19_11 : CoreCert :=
  ⟨1, [0, 4, 5, 9, 14, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 5 (some (4, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 1))), (9, .packing (some (6, 1))),
       (13, .packing (some (3, 1))), (14, .symmetric 15 none),
       (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_11` passes. -/
theorem small19_11_ok : coreOK (smallSetting 19) start finish small19_11 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 4, 7, 11, 15, 18]` with target `1`. -/
def small19_12 : CoreCert :=
  ⟨1, [0, 4, 7, 11, 15, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 5 (some (4, 1))),
       (7, .packing (some (3, 1))), (8, .packing (some (2, 1))), (11, .packing (some (2, 2))),
       (15, .packing (some (4, 2))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_12` passes. -/
theorem small19_12_ok : coreOK (smallSetting 19) start finish small19_12 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 6, 11, 12, 18]` with target `1`. -/
def small19_13 : CoreCert :=
  ⟨1, [0, 5, 6, 11, 12, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))),
       (6, .packing (some (1, 3))), (7, .packing (some (2, 1))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 2))), (13, .packing (some (3, 1))),
       (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_13` passes. -/
theorem small19_13_ok : coreOK (smallSetting 19) start finish small19_13 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 12, 14]` with target `1`. -/
def small19_14 : CoreCert :=
  ⟨1, [0, 5, 7, 9, 12, 14], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .symmetric 8 none),
       (14, .packing (some (5, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_14` passes. -/
theorem small19_14_ok : coreOK (smallSetting 19) start finish small19_14 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 11, 12, 18]` with target `1`. -/
def small19_15 : CoreCert :=
  ⟨1, [0, 5, 7, 11, 12, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (3, 2))),
       (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_15` passes. -/
theorem small19_15_ok : coreOK (smallSetting 19) start finish small19_15 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 8, 9, 14, 18]` with target `1`. -/
def small19_16 : CoreCert :=
  ⟨1, [0, 5, 8, 9, 14, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))),
       (8, .packing (some (2, 2))), (9, .packing (some (7, 1))), (14, .packing (some (3, 2))),
       (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_16` passes. -/
theorem small19_16_ok : coreOK (smallSetting 19) start finish small19_16 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 7, 8, 9, 17, 18]` with target `1`. -/
def small19_17 : CoreCert :=
  ⟨1, [0, 7, 8, 9, 17, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (3, 1))), (8, .packing (some (4, 1))),
       (9, .symmetric 17 none), (10, .packing (some (2, 1))), (16, .packing (some (2, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (6, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_17` passes. -/
theorem small19_17_ok : coreOK (smallSetting 19) start finish small19_17 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 7, 8, 11, 15, 18]` with target `1`. -/
def small19_18 : CoreCert :=
  ⟨1, [0, 7, 8, 11, 15, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (3, 1))), (8, .packing (some (3, 1))),
       (11, .packing (some (2, 2))), (15, .packing (some (4, 2))),
       (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_18` passes. -/
theorem small19_18_ok : coreOK (smallSetting 19) start finish small19_18 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 7, 9, 12, 14, 17]` with target `1`. -/
def small19_19 : CoreCert :=
  ⟨1, [0, 7, 9, 12, 14, 17], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (3, 2))), (9, .packing (some (3, 1))),
       (12, .packing (some (2, 2))), (14, .packing (some (5, 1))),
       (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small19_19` passes. -/
theorem small19_19_ok : coreOK (smallSetting 19) start finish small19_19 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 12, 14, 16, 17, 18]` with target `1`. -/
def small19_20 : CoreCert :=
  ⟨1, [0, 12, 14, 16, 17, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(12, .packing (some (2, 2))),
       (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))),
       (18, .packing (some (4, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small19_20` passes. -/
theorem small19_20_ok : coreOK (smallSetting 19) start finish small19_20 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 18, 19, 20, 21, 22]` with target `7`. -/
def small23_0 : CoreCert :=
  ⟨7, [0, 1, 2, 18, 19, 20, 21, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (18, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))),
       (20, .packing (some (2, 2))), (21, .symmetric 8 none),
       (22, .symmetric 16 none)], none, 1, false⟩]]⟩

/-- The certificate `small23_0` passes. -/
theorem small23_0_ok : coreOK (smallSetting 23) start finish small23_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 19, 20, 21, 22]` with target `10`. -/
def small23_1 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 19, 20, 21, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .packing (some (3, 1))),
       (21, .packing (some (5, 1))), (22, .symmetric 13 none)], none, 1, false⟩]]⟩

/-- The certificate `small23_1` passes. -/
theorem small23_1_ok : coreOK (smallSetting 23) start finish small23_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 20, 21, 22]` with target `13`. -/
def small23_2 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 20, 21, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 13 none), (2, .packing (some (5, 1))),
       (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (20, .packing (some (3, 1))),
       (21, .symmetric 5 (some (4, 1))), (22, .symmetric 10 none)], none, 1, false⟩]]⟩

/-- The certificate `small23_2` passes. -/
theorem small23_2_ok : coreOK (smallSetting 23) start finish small23_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 21, 22]` with target `16`. -/
def small23_3 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 21, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 16 none), (2, .symmetric 8 none),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- The certificate `small23_3` passes. -/
theorem small23_3_ok : coreOK (smallSetting 23) start finish small23_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 13, 14, 15, 16]` with target `12`. -/
def small24_0 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))),
       (3, .symmetric 4 (some (3, 1))), (13, .packing (some (4, 2))), (14, .packing (some (2, 2))),
       (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small24_0` passes. -/
theorem small24_0_ok : coreOK (smallSetting 24) start finish small24_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 9, 14, 16, 19, 21]` with target `12`. -/
def small24_1 : CoreCert :=
  ⟨12, [0, 2, 7, 9, 14, 16, 19, 21], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 2))), (7, .packing (some (4, 2))),
       (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (16, .packing (some (2, 2))),
       (19, .packing (some (4, 2))), (21, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small24_1` passes. -/
theorem small24_1_ok : coreOK (smallSetting 24) start finish small24_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 8, 10, 15, 17, 22]` with target `12`. -/
def small24_2 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 15, 17, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 4 (some (3, 1))),
       (5, .packing (some (4, 2))), (8, .packing (some (2, 2))), (10, .packing (some (2, 2))),
       (15, .symmetric 4 (some (3, 1))), (17, .packing (some (4, 2))),
       (22, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small24_2` passes. -/
theorem small24_2_ok : coreOK (smallSetting 24) start finish small24_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 8, 9, 10, 11, 21, 22, 23]` with target `12`. -/
def small24_3 : CoreCert :=
  ⟨12, [0, 8, 9, 10, 11, 21, 22, 23], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .packing (some (2, 2))),
       (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (11, .packing (some (4, 2))),
       (21, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 2))),
       (23, .packing (some (4, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small24_3` passes. -/
theorem small24_3_ok : coreOK (smallSetting 24) start finish small24_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 7, 10, 12, 17, 19, 24]` with target `2`. -/
def small26_0 : CoreCert :=
  ⟨2, [0, 3, 5, 7, 10, 12, 17, 19, 24], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (5, .packing (some (5, 1))),
       (7, .symmetric 4 (some (3, 1))), (10, .packing (some (3, 1))), (12, .packing (some (4, 2))),
       (17, .packing (some (3, 1))), (19, .packing (some (1, 3))),
       (24, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small26_0` passes. -/
theorem small26_0_ok : coreOK (smallSetting 26) start finish small26_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 9, 10, 11, 12, 13, 23, 24, 25]` with target `14`. -/
def small26_1 : CoreCert :=
  ⟨14, [0, 9, 10, 11, 12, 13, 23, 24, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))),
       (12, .packing (some (4, 2))), (13, .packing (some (1, 3))),
       (23, .symmetric 4 (some (3, 1))), (24, .packing (some (2, 2))),
       (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small26_1` passes. -/
theorem small26_1_ok : coreOK (smallSetting 26) start finish small26_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 12, 14, 17, 19, 21, 24]` with target `18`. -/
def small26_2 : CoreCert :=
  ⟨18, [0, 5, 7, 12, 14, 17, 19, 21, 24], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (2, 2))), (7, .symmetric 10 none),
       (12, .symmetric 8 none), (14, .symmetric 5 (some (4, 1))), (17, .packing (some (3, 1))),
       (19, .symmetric 16 none), (21, .packing (some (3, 1))),
       (24, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small26_2` passes. -/
theorem small26_2_ok : coreOK (smallSetting 26) start finish small26_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 11, 12, 13, 14, 23, 24, 25]` with target `4`. -/
def small26_3 : CoreCert :=
  ⟨4, [0, 1, 11, 12, 13, 14, 23, 24, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (1, 3))),
       (14, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))),
       (24, .packing (some (2, 2))), (25, .packing (some (7, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small26_3` passes. -/
theorem small26_3_ok : coreOK (smallSetting 26) start finish small26_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 11, 12, 13, 14, 15, 24, 25]` with target `6`. -/
def small26_4 : CoreCert :=
  ⟨6, [0, 1, 11, 12, 13, 14, 15, 24, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))),
       (11, .packing (some (3, 1))), (12, .symmetric 7 none), (13, .packing (some (1, 3))),
       (14, .packing (some (2, 2))), (15, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small26_4` passes. -/
theorem small26_4_ok : coreOK (smallSetting 26) start finish small26_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 5, 7, 9, 12, 14, 19, 21]` with target `8`. -/
def small26_5 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9, 12, 14, 19, 21], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))),
       (5, .packing (some (3, 1))), (7, .symmetric 16 none), (9, .packing (some (3, 1))),
       (12, .symmetric 5 (some (4, 1))), (14, .symmetric 8 none), (19, .symmetric 10 none),
       (21, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small26_5` passes. -/
theorem small26_5_ok : coreOK (smallSetting 26) start finish small26_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 11, 12, 13, 14, 15, 25]` with target `20`. -/
def small26_6 : CoreCert :=
  ⟨20, [0, 1, 2, 11, 12, 13, 14, 15, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (12, .packing (some (2, 2))), (13, .packing (some (1, 3))),
       (14, .symmetric 7 none), (15, .packing (some (3, 1))),
       (25, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small26_6` passes. -/
theorem small26_6_ok : coreOK (smallSetting 26) start finish small26_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 12, 13, 14, 15, 25]` with target `22`. -/
def small26_7 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 12, 13, 14, 15, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (7, 1))), (2, .packing (some (2, 2))),
       (3, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))),
       (14, .packing (some (3, 2))), (15, .packing (some (3, 1))),
       (25, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small26_7` passes. -/
theorem small26_7_ok : coreOK (smallSetting 26) start finish small26_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 13, 14, 15, 16, 17]` with target `12`. -/
def small26_8 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16, 17], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))),
       (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (4, 2))),
       (15, .packing (some (2, 2))), (16, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small26_8` passes. -/
theorem small26_8_ok : coreOK (smallSetting 26) start finish small26_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 9, 14, 16, 19, 21, 23]` with target `24`. -/
def small26_9 : CoreCert :=
  ⟨24, [0, 2, 7, 9, 14, 16, 19, 21, 23], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))),
       (9, .packing (some (3, 1))), (14, .packing (some (4, 2))), (16, .packing (some (3, 1))),
       (19, .symmetric 4 (some (3, 1))), (21, .packing (some (5, 1))),
       (23, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small26_9` passes. -/
theorem small26_9_ok : coreOK (smallSetting 26) start finish small26_9 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 21, 22, 23, 24, 25, 26, 27, 28]` with target `4`. -/
def small29_0 : CoreCert :=
  ⟨4, [0, 1, 21, 22, 23, 24, 25, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))),
       (24, .symmetric 5 (some (4, 1))), (25, .packing (some (5, 1))),
       (26, .packing (some (3, 2))), (27, .packing (some (5, 2))),
       (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small29_0` passes. -/
theorem small29_0_ok : coreOK (smallSetting 29) start finish small29_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 22, 23, 24, 25, 26, 27, 28]` with target `7`. -/
def small29_1 : CoreCert :=
  ⟨7, [0, 1, 2, 22, 23, 24, 25, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (4, 2))),
       (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small29_1` passes. -/
theorem small29_1_ok : coreOK (smallSetting 29) start finish small29_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 24, 25, 26, 27, 28]` with target `13`. -/
def small29_2 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 24, 25, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 13 none), (2, .packing (some (5, 1))),
       (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))),
       (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small29_2` passes. -/
theorem small29_2_ok : coreOK (smallSetting 29) start finish small29_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 25, 26, 27, 28]` with target `16`. -/
def small29_3 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 25, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (25, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .packing (some (5, 1))),
       (28, .symmetric 13 none)], none, 1, false⟩]]⟩

/-- The certificate `small29_3` passes. -/
theorem small29_3_ok : coreOK (smallSetting 29) start finish small29_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 27, 28]` with target `22`. -/
def small29_4 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (27, .packing (some (3, 1))),
       (28, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- The certificate `small29_4` passes. -/
theorem small29_4_ok : coreOK (smallSetting 29) start finish small29_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 28]` with target `25`. -/
def small29_5 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))),
       (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small29_5` passes. -/
theorem small29_5_ok : coreOK (smallSetting 29) start finish small29_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 6, 11, 16, 17, 21, 22, 27, 28]` with target `4`. -/
def small32_0 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11, 16, 17, 21, 22, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .packing (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (4, 2))),
       (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .packing (some (2, 2))), (27, .packing (some (4, 2))),
       (28, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_0` passes. -/
theorem small32_0_ok : coreOK (smallSetting 32) start finish small32_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 10, 14, 15, 19, 23, 24, 28]` with target `4`. -/
def small32_1 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 10, 14, 15, 19, 23, 24, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .packing (some (7, 1))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))),
       (14, .packing (some (5, 2))), (15, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (23, .packing (some (1, 3))), (24, .packing (some (3, 1))),
       (28, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- The certificate `small32_1` passes. -/
theorem small32_1_ok : coreOK (smallSetting 32) start finish small32_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 13, 16, 17, 21, 25, 28, 29]` with target `4`. -/
def small32_2 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 16, 17, 21, 25, 28, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))),
       (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))),
       (21, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))),
       (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_2` passes. -/
theorem small32_2_ok : coreOK (smallSetting 32) start finish small32_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 13, 17, 21, 24, 25, 28, 29]` with target `4`. -/
def small32_3 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 17, 21, 24, 25, 28, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))),
       (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))),
       (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 none),
       (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_3` passes. -/
theorem small32_3_ok : coreOK (smallSetting 32) start finish small32_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 13, 14, 15, 16, 17, 28, 29, 30, 31]` with target `4`. -/
def small32_4 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16, 17, 28, 29, 30, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (13, .packing (some (3, 1))), (14, .packing (some (5, 1))), (15, .packing (some (9, 1))),
       (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))),
       (28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (5, 1))),
       (31, .packing (some (9, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_4` passes. -/
theorem small32_4_ok : coreOK (smallSetting 32) start finish small32_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31]` with target `4`. -/
def small32_5 : CoreCert :=
  ⟨4, [0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))),
       (27, .packing (some (2, 2))), (28, .symmetric 7 none), (29, .packing (some (7, 1))),
       (30, .packing (some (5, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small32_5` passes. -/
theorem small32_5_ok : coreOK (smallSetting 32) start finish small32_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 9, 13, 16, 19, 22, 25, 28, 29]` with target `4`. -/
def small32_6 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13, 16, 19, 22, 25, 28, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (4, 2))), (6, .packing (some (2, 2))),
       (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))),
       (19, .packing (some (4, 2))), (22, .packing (some (2, 2))),
       (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))),
       (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_6` passes. -/
theorem small32_6_ok : coreOK (smallSetting 32) start finish small32_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 10, 14, 17, 21, 24, 25, 28, 31]` with target `4`. -/
def small32_7 : CoreCert :=
  ⟨4, [0, 3, 7, 10, 14, 17, 21, 24, 25, 28, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (2, 2))), (7, .packing (some (1, 3))),
       (10, .packing (some (2, 2))), (14, .packing (some (5, 2))),
       (17, .symmetric 4 (some (3, 1))), (21, .packing (some (7, 1))),
       (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 none),
       (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_7` passes. -/
theorem small32_7_ok : coreOK (smallSetting 32) start finish small32_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 11, 15, 16, 19, 23, 27, 28, 31]` with target `4`. -/
def small32_8 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 16, 19, 23, 27, 28, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (1, 3))),
       (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))),
       (28, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_8` passes. -/
theorem small32_8_ok : coreOK (smallSetting 32) start finish small32_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 11, 15, 19, 23, 24, 27, 28, 31]` with target `4`. -/
def small32_9 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 19, 23, 24, 27, 28, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))),
       (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (27, .packing (some (3, 1))),
       (28, .symmetric 7 none), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_9` passes. -/
theorem small32_9_ok : coreOK (smallSetting 32) start finish small32_9 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 14, 16, 21, 23, 25, 28, 30]` with target `4`. -/
def small32_10 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14, 16, 21, 23, 25, 28, 30], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (7, .packing (some (9, 1))),
       (9, .symmetric 4 (some (3, 1))), (14, .packing (some (5, 1))), (16, .packing (some (1, 3))),
       (21, .packing (some (3, 1))), (23, .packing (some (9, 1))),
       (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))),
       (30, .packing (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_10` passes. -/
theorem small32_10_ok : coreOK (smallSetting 32) start finish small32_10 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 7, 9, 11, 13, 15, 17, 24, 26, 28, 30]` with target `4`. -/
def small32_11 : CoreCert :=
  ⟨4, [0, 7, 9, 11, 13, 15, 17, 24, 26, 28, 30], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (3, 1))),
       (9, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .packing (some (7, 1))),
       (15, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))),
       (24, .packing (some (3, 1))), (26, .packing (some (2, 2))), (28, .symmetric 7 none),
       (30, .packing (some (5, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small32_11` passes. -/
theorem small32_11_ok : coreOK (smallSetting 32) start finish small32_11 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 17, 18, 19, 20, 21]` with target `16`. -/
def small32_12 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 17, 18, 19, 20, 21], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (17, .packing (some (1, 3))), (18, .packing (some (3, 2))), (19, .packing (some (2, 2))),
       (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_12` passes. -/
theorem small32_12_ok : coreOK (smallSetting 32) start finish small32_12 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 27, 28, 29, 30, 31]` with target `16`. -/
def small32_13 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 27, 28, 29, 30, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))),
       (29, .packing (some (2, 2))), (30, .packing (some (3, 2))),
       (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small32_13` passes. -/
theorem small32_13_ok : coreOK (smallSetting 32) start finish small32_13 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 4, 5, 9, 13, 17, 20, 21, 25, 29]` with target `16`. -/
def small32_14 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 20, 21, 25, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))),
       (13, .packing (some (3, 1))), (17, .packing (some (3, 1))),
       (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))),
       (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_14` passes. -/
theorem small32_14_ok : coreOK (smallSetting 32) start finish small32_14 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 4, 5, 9, 13, 17, 21, 25, 28, 29]` with target `16`. -/
def small32_15 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 21, 25, 28, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))),
       (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))),
       (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))),
       (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_15` passes. -/
theorem small32_15_ok : coreOK (smallSetting 32) start finish small32_15 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 4, 7, 10, 13, 17, 20, 23, 26, 29]` with target `16`. -/
def small32_16 : CoreCert :=
  ⟨16, [0, 1, 4, 7, 10, 13, 17, 20, 23, 26, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (4, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (10, .packing (some (3, 2))),
       (13, .packing (some (1, 3))), (17, .packing (some (3, 1))),
       (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))),
       (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small32_16` passes. -/
theorem small32_16_ok : coreOK (smallSetting 32) start finish small32_16 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 12, 13, 17, 20, 21, 25, 29]` with target `16`. -/
def small32_17 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 20, 21, 25, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))),
       (21, .packing (some (3, 1))), (25, .packing (some (3, 1))),
       (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_17` passes. -/
theorem small32_17_ok : coreOK (smallSetting 32) start finish small32_17 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 5, 9, 12, 13, 17, 21, 25, 28, 29]` with target `16`. -/
def small32_18 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 21, 25, 28, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))),
       (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_18` passes. -/
theorem small32_18_ok : coreOK (smallSetting 32) start finish small32_18 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 6, 7, 11, 12, 17, 22, 23, 27, 28]` with target `16`. -/
def small32_19 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 11, 12, 17, 22, 23, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (6, .packing (some (3, 2))),
       (7, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))),
       (17, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))),
       (27, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_19` passes. -/
theorem small32_19_ok : coreOK (smallSetting 32) start finish small32_19 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 6, 7, 12, 13, 19, 20, 25, 26, 31]` with target `16`. -/
def small32_20 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 12, 13, 19, 20, 25, 26, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))), (6, .packing (some (3, 2))),
       (7, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))),
       (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))),
       (25, .packing (some (2, 2))), (26, .packing (some (3, 2))),
       (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_20` passes. -/
theorem small32_20_ok : coreOK (smallSetting 32) start finish small32_20 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 9, 10, 11, 12, 20, 21, 22, 23, 31]` with target `16`. -/
def small32_21 : CoreCert :=
  ⟨16, [0, 1, 9, 10, 11, 12, 20, 21, 22, 23, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))), (9, .packing (some (3, 1))),
       (10, .packing (some (3, 2))), (11, .packing (some (1, 3))),
       (12, .symmetric 4 (some (3, 1))), (20, .symmetric 4 (some (3, 1))),
       (21, .packing (some (1, 3))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))),
       (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small32_21` passes. -/
theorem small32_21_ok : coreOK (smallSetting 32) start finish small32_21 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 4, 9, 11, 13, 18, 20, 25, 27, 29]` with target `16`. -/
def small32_22 : CoreCert :=
  ⟨16, [0, 2, 4, 9, 11, 13, 18, 20, 25, 27, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 2))),
       (4, .symmetric 4 (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))),
       (13, .packing (some (3, 1))), (18, .packing (some (3, 2))),
       (20, .symmetric 4 (some (3, 1))), (25, .packing (some (1, 3))),
       (27, .packing (some (2, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_22` passes. -/
theorem small32_22_ok : coreOK (smallSetting 32) start finish small32_22 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 4, 11, 13, 15, 17, 19, 21, 28, 30]` with target `16`. -/
def small32_23 : CoreCert :=
  ⟨16, [0, 2, 4, 11, 13, 15, 17, 19, 21, 28, 30], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 2))),
       (4, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (13, .packing (some (2, 2))),
       (15, .packing (some (1, 3))), (17, .packing (some (1, 3))), (19, .packing (some (2, 2))),
       (21, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))),
       (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small32_23` passes. -/
theorem small32_23_ok : coreOK (smallSetting 32) start finish small32_23 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 4, 7, 11, 14, 18, 21, 25, 28, 29]` with target `16`. -/
def small32_24 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 14, 18, 21, 25, 28, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (4, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (11, .packing (some (2, 2))),
       (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (21, .packing (some (2, 2))),
       (25, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))),
       (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_24` passes. -/
theorem small32_24_ok : coreOK (smallSetting 32) start finish small32_24 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 4, 7, 11, 15, 19, 20, 23, 27, 31]` with target `16`. -/
def small32_25 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 20, 23, 27, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (15, .packing (some (3, 1))), (19, .packing (some (3, 1))),
       (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))),
       (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_25` passes. -/
theorem small32_25_ok : coreOK (smallSetting 32) start finish small32_25 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 4, 7, 11, 15, 19, 23, 27, 28, 31]` with target `16`. -/
def small32_26 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 23, 27, 28, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))),
       (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))),
       (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_26` passes. -/
theorem small32_26_ok : coreOK (smallSetting 32) start finish small32_26 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 7, 12, 14, 19, 21, 23, 28, 30]` with target `16`. -/
def small32_27 : CoreCert :=
  ⟨16, [0, 3, 5, 7, 12, 14, 19, 21, 23, 28, 30], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (5, .packing (some (2, 2))),
       (7, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))),
       (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3))),
       (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small32_27` passes. -/
theorem small32_27_ok : coreOK (smallSetting 32) start finish small32_27 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 9, 12, 15, 17, 20, 23, 26, 29]` with target `16`. -/
def small32_28 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 17, 20, 23, 26, 29], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))),
       (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (26, .packing (some (3, 2))),
       (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small32_28` passes. -/
theorem small32_28_ok : coreOK (smallSetting 32) start finish small32_28 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 9, 12, 15, 19, 22, 25, 28, 31]` with target `16`. -/
def small32_29 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 19, 22, 25, 28, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))),
       (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))),
       (19, .packing (some (1, 3))), (22, .packing (some (3, 2))), (25, .packing (some (2, 2))),
       (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_29` passes. -/
theorem small32_29_ok : coreOK (smallSetting 32) start finish small32_29 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 11, 12, 15, 19, 20, 23, 27, 31]` with target `16`. -/
def small32_30 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 20, 23, 27, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))),
       (15, .packing (some (3, 1))), (19, .packing (some (3, 1))),
       (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))),
       (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_30` passes. -/
theorem small32_30_ok : coreOK (smallSetting 32) start finish small32_30 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 11, 12, 15, 19, 23, 27, 28, 31]` with target `16`. -/
def small32_31 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 23, 27, 28, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))),
       (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))),
       (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))),
       (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_31` passes. -/
theorem small32_31_ok : coreOK (smallSetting 32) start finish small32_31 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 4, 5, 9, 10, 15, 20, 21, 25, 26, 31]` with target `16`. -/
def small32_32 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 10, 15, 20, 21, 25, 26, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 4 (some (3, 1))),
       (5, .packing (some (1, 3))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))),
       (15, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))),
       (21, .packing (some (1, 3))), (25, .packing (some (3, 1))), (26, .packing (some (3, 2))),
       (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small32_32` passes. -/
theorem small32_32_ok : coreOK (smallSetting 32) start finish small32_32 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 4, 5, 9, 13, 14, 18, 19, 23, 27, 28]` with target `16`. -/
def small32_33 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 13, 14, 18, 19, 23, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 4 (some (3, 1))),
       (5, .packing (some (2, 2))), (9, .packing (some (1, 3))), (13, .packing (some (3, 1))),
       (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (19, .packing (some (3, 1))),
       (23, .packing (some (1, 3))), (27, .packing (some (2, 2))),
       (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small32_33` passes. -/
theorem small32_33_ok : coreOK (smallSetting 32) start finish small32_33 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27]` with target `16`. -/
def small32_34 : CoreCert :=
  ⟨16, [0, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (1, 3))), (7, .packing (some (3, 1))),
       (10, .packing (some (3, 2))), (12, .symmetric 4 (some (3, 1))),
       (15, .packing (some (2, 2))), (17, .packing (some (2, 2))),
       (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 2))),
       (25, .packing (some (3, 1))), (27, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small32_34` passes. -/
theorem small32_34_ok : coreOK (smallSetting 32) start finish small32_34 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 11, 12, 13, 14, 15, 27, 28, 29, 30, 31]` with target `16`. -/
def small32_35 : CoreCert :=
  ⟨16, [0, 11, 12, 13, 14, 15, 27, 28, 29, 30, 31], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(11, .packing (some (3, 1))),
       (12, .symmetric 4 (some (3, 1))), (13, .packing (some (2, 2))),
       (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (27, .packing (some (3, 1))),
       (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))),
       (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small32_35` passes. -/
theorem small32_35_ok : coreOK (smallSetting 32) start finish small32_35 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 34, 35]` with target `12`. -/
def small36_0 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 34, 35], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))),
       (3, .symmetric 4 (some (3, 1))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))),
       (19, .packing (some (4, 2))), (20, .packing (some (2, 2))),
       (21, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))),
       (34, .packing (some (3, 1))), (35, .packing (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small36_0` passes. -/
theorem small36_0_ok : coreOK (smallSetting 36) start finish small36_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 8, 10, 13, 18, 21, 23, 26, 31, 34]` with target `12`. -/
def small36_1 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 13, 18, 21, 23, 26, 31, 34], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 4 (some (3, 1))),
       (5, .packing (some (5, 1))), (8, .packing (some (2, 2))), (10, .packing (some (3, 1))),
       (13, .packing (some (4, 2))), (18, .packing (some (1, 3))),
       (21, .symmetric 4 (some (3, 1))), (23, .packing (some (5, 1))),
       (26, .packing (some (2, 2))), (31, .packing (some (4, 2))),
       (34, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small36_1` passes. -/
theorem small36_1_ok : coreOK (smallSetting 36) start finish small36_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 10, 11, 14, 18, 21, 22, 25, 29, 32]` with target `12`. -/
def small36_2 : CoreCert :=
  ⟨12, [0, 3, 7, 10, 11, 14, 18, 21, 22, 25, 29, 32], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 4 (some (3, 1))),
       (7, .packing (some (4, 2))), (10, .packing (some (3, 1))), (11, .packing (some (5, 1))),
       (14, .packing (some (2, 2))), (18, .packing (some (1, 3))),
       (21, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))),
       (25, .packing (some (4, 2))), (29, .packing (some (5, 1))),
       (32, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small36_2` passes. -/
theorem small36_2_ok : coreOK (smallSetting 36) start finish small36_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 14, 16, 18, 23, 25, 27, 29, 34, 36]` with target `2`. -/
def small38_0 : CoreCert :=
  ⟨2, [0, 5, 7, 9, 14, 16, 18, 23, 25, 27, 29, 34, 36], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (7, .packing (some (5, 1))),
       (9, .packing (some (1, 3))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))),
       (18, .packing (some (1, 3))), (23, .packing (some (3, 1))), (25, .packing (some (2, 2))),
       (27, .packing (some (4, 2))), (29, .symmetric 4 (some (3, 1))),
       (34, .packing (some (3, 1))), (36, .packing (some (3, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small38_0` passes. -/
theorem small38_0_ok : coreOK (smallSetting 38) start finish small38_0 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37]` with target `20`. -/
def small38_1 : CoreCert :=
  ⟨20, [0, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))),
       (17, .packing (some (7, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))),
       (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))),
       (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small38_1` passes. -/
theorem small38_1_ok : coreOK (smallSetting 38) start finish small38_1 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37]` with target `22`. -/
def small38_2 : CoreCert :=
  ⟨22, [0, 1, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .symmetric 4 (some (3, 1))),
       (16, .packing (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))),
       (19, .packing (some (1, 3))), (33, .packing (some (3, 1))),
       (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))),
       (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small38_2` passes. -/
theorem small38_2_ok : coreOK (smallSetting 38) start finish small38_2 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 7, 9, 11, 16, 18, 20, 25, 27, 29, 34, 36]` with target `24`. -/
def small38_3 : CoreCert :=
  ⟨24, [0, 5, 7, 9, 11, 16, 18, 20, 25, 27, 29, 34, 36], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))),
       (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2))),
       (18, .packing (some (1, 3))), (20, .symmetric 5 (some (4, 1))),
       (25, .symmetric 4 (some (3, 1))), (27, .packing (some (7, 1))), (29, .symmetric 10 none),
       (34, .packing (some (3, 1))), (36, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- The certificate `small38_3` passes. -/
theorem small38_3_ok : coreOK (smallSetting 38) start finish small38_3 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37]` with target `4`. -/
def small38_4 : CoreCert :=
  ⟨4, [0, 1, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (15, .packing (some (3, 1))), (16, .symmetric 5 (some (4, 1))),
       (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))),
       (20, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))),
       (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))),
       (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small38_4` passes. -/
theorem small38_4_ok : coreOK (smallSetting 38) start finish small38_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 15, 16, 17, 18, 19, 20, 21, 34, 35, 36, 37]` with target `6`. -/
def small38_5 : CoreCert :=
  ⟨6, [0, 1, 15, 16, 17, 18, 19, 20, 21, 34, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (2, 2))),
       (15, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (5, 1))),
       (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))),
       (21, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .packing (some (5, 1))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- The certificate `small38_5` passes. -/
theorem small38_5_ok : coreOK (smallSetting 38) start finish small38_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 9, 11, 16, 18, 20, 25, 27, 29, 31, 36]` with target `8`. -/
def small38_6 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 11, 16, 18, 20, 25, 27, 29, 31, 36], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))),
       (16, .packing (some (3, 1))), (18, .packing (some (4, 2))), (20, .packing (some (3, 2))),
       (25, .packing (some (3, 1))), (27, .packing (some (5, 1))), (29, .packing (some (1, 3))),
       (31, .packing (some (3, 1))), (36, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small38_6` passes. -/
theorem small38_6_ok : coreOK (smallSetting 38) start finish small38_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37]` with target `26`. -/
def small38_7 : CoreCert :=
  ⟨26, [0, 1, 2, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))),
       (15, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1))),
       (17, .packing (some (2, 2))), (18, .packing (some (4, 2))), (19, .packing (some (1, 3))),
       (20, .symmetric 7 none), (21, .packing (some (3, 1))), (35, .symmetric 4 (some (3, 1))),
       (36, .packing (some (2, 2))), (37, .packing (some (4, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small38_7` passes. -/
theorem small38_7_ok : coreOK (smallSetting 38) start finish small38_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 35, 36, 37]` with target `28`. -/
def small38_8 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (7, 1))), (2, .packing (some (2, 2))),
       (3, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (2, 2))),
       (18, .symmetric 10 none), (19, .packing (some (1, 3))), (20, .packing (some (3, 2))),
       (21, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .symmetric 5 (some (4, 1))), (37, .symmetric 10 none)], none, 1, false⟩]]⟩

/-- The certificate `small38_8` passes. -/
theorem small38_8_ok : coreOK (smallSetting 38) start finish small38_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 7, 9, 11, 13, 18, 20, 22, 27, 29, 31, 36]` with target `30`. -/
def small38_9 : CoreCert :=
  ⟨30, [0, 2, 7, 9, 11, 13, 18, 20, 22, 27, 29, 31, 36], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (2, 2))), (7, .packing (some (3, 1))),
       (9, .packing (some (1, 3))), (11, .packing (some (5, 1))), (13, .packing (some (3, 1))),
       (18, .packing (some (3, 2))), (20, .packing (some (4, 2))), (22, .packing (some (3, 1))),
       (27, .packing (some (2, 2))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))),
       (36, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_9` passes. -/
theorem small38_9_ok : coreOK (smallSetting 38) start finish small38_9 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 35, 36, 37]` with target `10`. -/
def small38_10 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 35, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 2))),
       (19, .packing (some (1, 3))), (20, .symmetric 10 none), (21, .packing (some (2, 2))),
       (22, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))),
       (37, .packing (some (7, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_10` passes. -/
theorem small38_10_ok : coreOK (smallSetting 38) start finish small38_10 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 36, 37]` with target `12`. -/
def small38_11 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 36, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))),
       (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .symmetric 7 none),
       (19, .packing (some (1, 3))), (20, .packing (some (4, 2))), (21, .packing (some (2, 2))),
       (22, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))),
       (36, .packing (some (3, 1))), (37, .packing (some (5, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_11` passes. -/
theorem small38_11_ok : coreOK (smallSetting 38) start finish small38_11 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 4, 9, 11, 13, 18, 20, 22, 27, 29, 31, 33]` with target `14`. -/
def small38_12 : CoreCert :=
  ⟨14, [0, 2, 4, 9, 11, 13, 18, 20, 22, 27, 29, 31, 33], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 7 none), (4, .packing (some (3, 1))),
       (9, .symmetric 10 none), (11, .packing (some (7, 1))), (13, .symmetric 4 (some (3, 1))),
       (18, .symmetric 5 (some (4, 1))), (20, .packing (some (1, 3))),
       (22, .packing (some (2, 2))), (27, .packing (some (3, 1))), (29, .packing (some (1, 3))),
       (31, .packing (some (2, 2))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_12` passes. -/
theorem small38_12_ok : coreOK (smallSetting 38) start finish small38_12 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 37]` with target `32`. -/
def small38_13 : CoreCert :=
  ⟨32, [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))),
       (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (17, .packing (some (3, 1))),
       (18, .packing (some (2, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))),
       (21, .packing (some (5, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))),
       (37, .packing (some (2, 2)))], none, 1, false⟩]]⟩

/-- The certificate `small38_13` passes. -/
theorem small38_13_ok : coreOK (smallSetting 38) start finish small38_13 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 37]` with target `34`. -/
def small38_14 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (3, 1))),
       (18, .symmetric 4 (some (3, 1))), (19, .packing (some (1, 3))),
       (20, .packing (some (1, 3))), (21, .packing (some (5, 1))),
       (22, .symmetric 5 (some (4, 1))), (23, .packing (some (3, 1))),
       (37, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_14` passes. -/
theorem small38_14_ok : coreOK (smallSetting 38) start finish small38_14 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 25]` with target `18`. -/
def small38_15 : CoreCert :=
  ⟨18, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (7, 1))),
       (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_15` passes. -/
theorem small38_15_ok : coreOK (smallSetting 38) start finish small38_15 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 4, 9, 11, 13, 15, 20, 22, 24, 29, 31, 33]` with target `36`. -/
def small38_16 : CoreCert :=
  ⟨36, [0, 2, 4, 9, 11, 13, 15, 20, 22, 24, 29, 31, 33], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))),
       (9, .symmetric 4 (some (3, 1))), (11, .packing (some (4, 2))), (13, .packing (some (2, 2))),
       (15, .packing (some (3, 1))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))),
       (24, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (5, 1))),
       (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_16` passes. -/
theorem small38_16_ok : coreOK (smallSetting 38) start finish small38_16 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 37]` with target `16`. -/
def small38_17 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 37], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))),
       (22, .packing (some (2, 2))), (23, .symmetric 4 (some (3, 1))),
       (24, .packing (some (3, 1))), (37, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- The certificate `small38_17` passes. -/
theorem small38_17_ok : coreOK (smallSetting 38) start finish small38_17 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]` with target `1`. -/
def small41_0 : CoreCert :=
  ⟨1, [0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(28, .packing (some (3, 1))),
       (29, .packing (some (3, 1))), (30, .packing (some (3, 1))),
       (31, .symmetric 4 (some (3, 1))), (32, .packing (some (3, 1))),
       (33, .symmetric 5 (some (4, 1))), (34, .packing (some (2, 2))),
       (35, .packing (some (5, 1))), (36, .packing (some (3, 2))), (37, .symmetric 10 none),
       (38, .packing (some (1, 3))), (39, .packing (some (1, 3))),
       (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_0`. -/
theorem small41_0_c0 : chunkOK (smallSetting 41) small41_0 [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_0`. -/
theorem small41_0_c1 : chunkOK (smallSetting 41) small41_0 [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [28] = true := by
  decide +kernel

/-- The certificate `small41_0` passes, in 2 chunks. -/
theorem small41_0_ok : coreOK (smallSetting 41) start finish small41_0 = true := by
  refine coreOK_of_chunks [28] [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [[], [28]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_0_c0, small41_0_c1]

/-- The small-minimum certificate of the core `[0, 1, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]` with target `4`. -/
def small41_1 : CoreCert :=
  ⟨4, [0, 1, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))),
       (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))),
       (35, .packing (some (5, 1))), (36, .packing (some (5, 1))), (37, .packing (some (7, 1))),
       (38, .packing (some (1, 3))), (39, .packing (some (1, 3))),
       (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_1`. -/
theorem small41_1_c0 : chunkOK (smallSetting 41) small41_1 [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_1`. -/
theorem small41_1_c1 : chunkOK (smallSetting 41) small41_1 [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_1` passes, in 2 chunks. -/
theorem small41_1_ok : coreOK (smallSetting 41) start finish small41_1 = true := by
  refine coreOK_of_chunks [1] [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_1_c0, small41_1_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]` with target `7`. -/
def small41_2 : CoreCert :=
  ⟨7, [0, 1, 2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 7 none), (2, .packing (some (3, 1))),
       (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))),
       (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))),
       (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (4, 2))),
       (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_2`. -/
theorem small41_2_c0 : chunkOK (smallSetting 41) small41_2 [2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_2`. -/
theorem small41_2_c1 : chunkOK (smallSetting 41) small41_2 [2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_2` passes, in 2 chunks. -/
theorem small41_2_ok : coreOK (smallSetting 41) start finish small41_2 = true := by
  refine coreOK_of_chunks [1] [2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_2_c0, small41_2_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]` with target `10`. -/
def small41_3 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))),
       (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))),
       (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (7, 1))),
       (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_3`. -/
theorem small41_3_c0 : chunkOK (smallSetting 41) small41_3 [2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_3`. -/
theorem small41_3_c1 : chunkOK (smallSetting 41) small41_3 [2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_3` passes, in 2 chunks. -/
theorem small41_3_ok : coreOK (smallSetting 41) start finish small41_3 = true := by
  refine coreOK_of_chunks [1] [2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_3_c0, small41_3_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40]` with target `13`. -/
def small41_4 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))),
       (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (32, .packing (some (3, 1))),
       (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))),
       (35, .packing (some (2, 2))), (36, .packing (some (2, 2))), (37, .symmetric 7 none),
       (38, .packing (some (7, 1))), (39, .packing (some (1, 3))),
       (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_4`. -/
theorem small41_4_c0 : chunkOK (smallSetting 41) small41_4 [2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_4`. -/
theorem small41_4_c1 : chunkOK (smallSetting 41) small41_4 [2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_4` passes, in 2 chunks. -/
theorem small41_4_ok : coreOK (smallSetting 41) start finish small41_4 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_4_c0, small41_4_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40]` with target `16`. -/
def small41_5 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))),
       (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))),
       (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .symmetric 5 (some (4, 1))), (37, .packing (some (5, 1))),
       (38, .packing (some (3, 2))), (39, .packing (some (1, 3))),
       (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_5`. -/
theorem small41_5_c0 : chunkOK (smallSetting 41) small41_5 [2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_5`. -/
theorem small41_5_c1 : chunkOK (smallSetting 41) small41_5 [2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_5` passes, in 2 chunks. -/
theorem small41_5_ok : coreOK (smallSetting 41) start finish small41_5 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_5_c0, small41_5_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40]` with target `19`. -/
def small41_6 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))),
       (39, .packing (some (4, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_6`. -/
theorem small41_6_c0 : chunkOK (smallSetting 41) small41_6 [2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_6`. -/
theorem small41_6_c1 : chunkOK (smallSetting 41) small41_6 [2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_6` passes, in 2 chunks. -/
theorem small41_6_ok : coreOK (smallSetting 41) start finish small41_6 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_6_c0, small41_6_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40]` with target `22`. -/
def small41_7 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (35, .packing (some (3, 1))),
       (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))),
       (39, .packing (some (7, 1))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_7`. -/
theorem small41_7_c0 : chunkOK (smallSetting 41) small41_7 [2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_7`. -/
theorem small41_7_c1 : chunkOK (smallSetting 41) small41_7 [2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_7` passes, in 2 chunks. -/
theorem small41_7_ok : coreOK (smallSetting 41) start finish small41_7 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_7_c0, small41_7_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40]` with target `25`. -/
def small41_8 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))),
       (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))),
       (38, .packing (some (2, 2))), (39, .packing (some (3, 2))),
       (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_8`. -/
theorem small41_8_c0 : chunkOK (smallSetting 41) small41_8 [2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_8`. -/
theorem small41_8_c1 : chunkOK (smallSetting 41) small41_8 [2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_8` passes, in 2 chunks. -/
theorem small41_8_ok : coreOK (smallSetting 41) start finish small41_8 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_8_c0, small41_8_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40]` with target `28`. -/
def small41_9 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))),
       (39, .packing (some (5, 1))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_9`. -/
theorem small41_9_c0 : chunkOK (smallSetting 41) small41_9 [2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_9`. -/
theorem small41_9_c1 : chunkOK (smallSetting 41) small41_9 [2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_9` passes, in 2 chunks. -/
theorem small41_9_ok : coreOK (smallSetting 41) start finish small41_9 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_9_c0, small41_9_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40]` with target `31`. -/
def small41_10 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (7, 1))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))),
       (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (38, .packing (some (3, 1))),
       (39, .symmetric 5 (some (4, 1))), (40, .symmetric 10 none)], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_10`. -/
theorem small41_10_c0 : chunkOK (smallSetting 41) small41_10 [2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_10`. -/
theorem small41_10_c1 : chunkOK (smallSetting 41) small41_10 [2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_10` passes, in 2 chunks. -/
theorem small41_10_ok : coreOK (smallSetting 41) start finish small41_10 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_10_c0, small41_10_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40]` with target `34`. -/
def small41_11 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (4, 2))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))),
       (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (39, .packing (some (3, 1))), (40, .symmetric 7 none)], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_11`. -/
theorem small41_11_c0 : chunkOK (smallSetting 41) small41_11 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_11`. -/
theorem small41_11_c1 : chunkOK (smallSetting 41) small41_11 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_11` passes, in 2 chunks. -/
theorem small41_11_ok : coreOK (smallSetting 41) start finish small41_11 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_11_c0, small41_11_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40]` with target `37`. -/
def small41_12 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (1, 3))), (4, .packing (some (7, 1))), (5, .packing (some (5, 1))),
       (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))),
       (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_12`. -/
theorem small41_12_c0 : chunkOK (smallSetting 41) small41_12 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_12`. -/
theorem small41_12_c1 : chunkOK (smallSetting 41) small41_12 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40] [1] = true := by
  decide +kernel

/-- The certificate `small41_12` passes, in 2 chunks. -/
theorem small41_12_ok : coreOK (smallSetting 41) start finish small41_12 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_12_c0, small41_12_c1]

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]` with target `40`. -/
def small41_13 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))),
       (3, .packing (some (1, 3))), (4, .symmetric 10 none), (5, .packing (some (3, 2))),
       (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1))),
       (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))),
       (12, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

/-- Chunk 0 of the coverage of `small41_13`. -/
theorem small41_13_c0 : chunkOK (smallSetting 41) small41_13 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [] = true := by
  decide +kernel

/-- Chunk 1 of the coverage of `small41_13`. -/
theorem small41_13_c1 : chunkOK (smallSetting 41) small41_13 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1] = true := by
  decide +kernel

/-- The certificate `small41_13` passes, in 2 chunks. -/
theorem small41_13_ok : coreOK (smallSetting 41) start finish small41_13 = true := by
  refine coreOK_of_chunks [1] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [[], [1]] (by decide +kernel) rfl
    (by decide +kernel) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  exacts [small41_13_c0, small41_13_c1]

end Erdos361.Certificates.Row26Widths
