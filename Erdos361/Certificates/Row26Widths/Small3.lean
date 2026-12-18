module

public import Erdos361.Certificates.Row26Widths.Settings

/-! # Row 26 width certificates, small minima, orders 13, 16, 17, 19, 23, 26, 29 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- The small-minimum certificate of the core `[0, 2, 4, 11]` with target `1`. -/
def small13_10 : CoreCert :=
  ⟨1, [0, 2, 4, 11], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 7 none), (4, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 7 none), (4, .packing (some (3, 1))),
       (11, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 7 none), (9, .packing (some (3, 1))),
       (11, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .packing (some (3, 1))), (9, .packing (some (3, 1))),
       (11, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 7 none), (4, .packing (some (3, 1))),
       (9, .packing (some (3, 1))),
       (11, .symmetric 6 (some (5, 1)))], some ⟨[2, 4, 4], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small13_10` passes. -/
theorem small13_10_ok : coreOK (smallSetting 13) start finish small13_10 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 6, 10]` with target `1`. -/
def small13_11 : CoreCert :=
  ⟨1, [0, 3, 6, 10], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 9 none), (6, .packing (some (4, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 9 none), (6, .packing (some (4, 1))),
       (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 9 none), (9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .packing (some (4, 1))), (9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .symmetric 9 none), (6, .packing (some (4, 1))),
       (9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1)))], some ⟨[3, 9, 9], false, 1⟩, 1, true⟩]]⟩

/-- The certificate `small13_11` passes. -/
theorem small13_11_ok : coreOK (smallSetting 13) start finish small13_11 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 4, 8, 12]` with target `1`. -/
def small13_12 : CoreCert :=
  ⟨1, [0, 4, 8, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 10 none), (8, .symmetric 5 (some (4, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 10 none), (8, .symmetric 5 (some (4, 1))),
       (12, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 10 none), (9, .packing (some (3, 1))),
       (12, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .symmetric 5 (some (4, 1))),
       (9, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 10 none), (8, .symmetric 5 (some (4, 1))),
       (9, .packing (some (3, 1))),
       (12, .packing (some (3, 1)))], some ⟨[4, 12], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small13_12` passes. -/
theorem small13_12_ok : coreOK (smallSetting 13) start finish small13_12 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 6, 11, 12]` with target `1`. -/
def small13_13 : CoreCert :=
  ⟨1, [0, 6, 11, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .packing (some (3, 2))),
       (11, .packing (some (2, 2)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .packing (some (3, 2))),
       (12, .packing (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(11, .packing (some (2, 2))),
       (12, .packing (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(6, .packing (some (3, 2))),
       (11, .packing (some (2, 2))),
       (12, .packing (some (5, 1)))], some ⟨[6, 11], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small13_13` passes. -/
theorem small13_13_ok : coreOK (smallSetting 13) start finish small13_13 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 10, 11, 12]` with target `1`. -/
def small13_14 : CoreCert :=
  ⟨1, [0, 10, 11, 12], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1))), (12, .symmetric 12 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(10, .symmetric 4 (some (3, 1))),
       (11, .symmetric 6 (some (5, 1))), (12, .symmetric 12 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(9, .packing (some (3, 1))),
       (10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (5, 1))),
       (12, .symmetric 12 none)], some ⟨[9, 9, 9], true, 1⟩, 2, true⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(9, .packing (some (3, 1))),
       (11, .symmetric 6 (some (5, 1))),
       (12, .symmetric 12 none)], some ⟨[9, 9, 9], true, 1⟩, 2, true⟩]]⟩

/-- The certificate `small13_14` passes. -/
theorem small13_14_ok : coreOK (smallSetting 13) start finish small13_14 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 7, 8, 9]` with target `4`. -/
def small16_65 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 9], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (4, 1))), (8, .packing none),
       (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (4, 1))), (8, .packing none),
       (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (4, 1))), (9, .symmetric 4 (some (3, 1))),
       (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))), (8, .packing none),
       (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (4, 1))), (8, .packing none),
       (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (4, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))),
       (15, .packing (some (3, 1)))], some ⟨[7, 7, 15], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small16_65` passes. -/
theorem small16_65_ok : coreOK (smallSetting 16) start finish small16_65 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 8, 9, 15]` with target `4`. -/
def small16_66 : CoreCert :=
  ⟨4, [0, 1, 8, 9, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (8, .packing none),
       (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (8, .packing none),
       (15, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))),
       (15, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))), (8, .packing none),
       (9, .symmetric 4 (some (3, 1))), (15, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (3, 1))), (8, .packing none),
       (9, .symmetric 4 (some (3, 1))), (15, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))),
       (15, .packing (some (4, 1)))], some ⟨[7, 15, 15], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small16_66` passes. -/
theorem small16_66_ok : coreOK (smallSetting 16) start finish small16_66 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 5, 8, 13]` with target `4`. -/
def small16_67 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (4, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none),
       (11, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (4, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (4, 1))),
       (5, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (4, 1))), (8, .packing none),
       (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))), (8, .packing none),
       (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (4, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1)))], some ⟨[3, 3, 11], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small16_67` passes. -/
theorem small16_67_ok : coreOK (smallSetting 16) start finish small16_67 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 3, 7, 11, 15]` with target `4`. -/
def small16_68 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (11, .packing (some (3, 1))), (12, .packing (some (3, 1))),
       (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (8, .packing none), (11, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (8, .packing none), (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (8, .packing none),
       (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(7, .packing (some (3, 1))), (8, .packing none),
       (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))),
       (8, .packing none), (11, .packing (some (3, 1))),
       (15, .packing (some (3, 1)))], some ⟨[3, 3, 3, 11], true, 1⟩, 3, true⟩]]⟩

/-- The certificate `small16_68` passes. -/
theorem small16_68_ok : coreOK (smallSetting 16) start finish small16_68 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 5, 8, 11, 13]` with target `4`. -/
def small16_69 : CoreCert :=
  ⟨4, [0, 5, 8, 11, 13], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none),
       (11, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (11, .packing (some (4, 1))),
       (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))), (8, .packing none),
       (11, .packing (some (4, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(5, .symmetric 4 (some (3, 1))), (8, .packing none),
       (11, .packing (some (4, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(3, .packing (some (3, 1))),
       (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (4, 1))),
       (13, .symmetric 4 (some (3, 1)))], some ⟨[3, 11, 11], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small16_69` passes. -/
theorem small16_69_ok : coreOK (smallSetting 16) start finish small16_69 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 12, 13, 14, 15, 16]` with target `1`. -/
def small17_4 : CoreCert :=
  ⟨1, [0, 12, 13, 14, 15, 16], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(12, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))),
       (15, .symmetric 8 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(12, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))),
       (16, .symmetric 16 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(12, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1))), (15, .symmetric 8 none),
       (16, .symmetric 16 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .symmetric 4 (some (3, 1))),
       (14, .packing (some (4, 1))), (15, .symmetric 8 none),
       (16, .symmetric 16 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(12, .packing (some (3, 1))),
       (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 none),
       (16, .symmetric 16 none)], some ⟨[12, 12, 16], false, 1⟩, 1, true⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(12, .packing (some (3, 1))),
       (14, .packing (some (4, 1))), (15, .symmetric 8 none),
       (16, .symmetric 16 none)], some ⟨[12, 16], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small17_4` passes. -/
theorem small17_4_ok : coreOK (smallSetting 17) start finish small17_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5]` with target `16`. -/
def small17_5 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 16 none), (2, .symmetric 8 none),
       (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 16 none), (2, .symmetric 8 none),
       (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 16 none), (3, .packing (some (4, 1))),
       (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 8 none), (3, .packing (some (4, 1))),
       (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 16 none), (2, .symmetric 8 none),
       (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))),
       (5, .packing (some (3, 1)))], some ⟨[1, 5, 5], false, 1⟩, 1, true⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 16 none), (2, .symmetric 8 none),
       (3, .packing (some (4, 1))), (5, .packing (some (3, 1)))], some ⟨[1, 5], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small17_5` passes. -/
theorem small17_5_ok : coreOK (smallSetting 17) start finish small17_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 2, 4, 6, 15, 17]` with target `1`. -/
def small19_21 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 15, 17], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (4, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (15, .packing (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (4, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (13, .packing (some (3, 1))),
       (17, .symmetric 9 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (4, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (15, .packing (some (4, 1))),
       (17, .symmetric 9 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (4, .symmetric 5 (some (4, 1))),
       (13, .packing (some (3, 1))), (15, .packing (some (4, 1))),
       (17, .symmetric 9 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (6, .packing (some (3, 1))),
       (13, .packing (some (3, 1))), (15, .packing (some (4, 1))),
       (17, .symmetric 9 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(4, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (13, .packing (some (3, 1))), (15, .packing (some (4, 1))),
       (17, .symmetric 9 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 10 none), (4, .symmetric 5 (some (4, 1))),
       (6, .packing (some (3, 1))), (13, .packing (some (3, 1))), (15, .packing (some (4, 1))),
       (17, .symmetric 9 none)], some ⟨[2, 6], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small19_21` passes. -/
theorem small19_21_ok : coreOK (smallSetting 19) start finish small19_21 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 8, 9, 16, 17, 18]` with target `1`. -/
def small19_22 : CoreCert :=
  ⟨1, [0, 8, 9, 16, 17, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))),
       (16, .packing (some (2, 2))), (17, .packing (some (2, 2)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))),
       (16, .packing (some (2, 2))), (18, .packing (some (7, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))),
       (17, .packing (some (2, 2))), (18, .packing (some (7, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .packing (some (5, 1))),
       (16, .packing (some (2, 2))), (17, .packing (some (2, 2))),
       (18, .packing (some (7, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(9, .packing (some (1, 3))),
       (16, .packing (some (2, 2))), (17, .packing (some (2, 2))),
       (18, .packing (some (7, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))),
       (16, .packing (some (2, 2))), (17, .packing (some (2, 2))),
       (18, .packing (some (7, 1)))], some ⟨[8, 18], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small19_22` passes. -/
theorem small19_22_ok : coreOK (smallSetting 19) start finish small19_22 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 14, 15, 16, 17, 18]` with target `1`. -/
def small19_23 : CoreCert :=
  ⟨1, [0, 14, 15, 16, 17, 18], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .packing (some (2, 2))),
       (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .packing (some (2, 2))),
       (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 none),
       (18, .symmetric 18 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 none),
       (18, .symmetric 18 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(15, .packing (some (2, 2))),
       (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 none),
       (18, .symmetric 18 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (14, .packing (some (3, 1))), (15, .packing (some (2, 2))),
       (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 none),
       (18, .symmetric 18 none)], some ⟨[13, 13, 13], true, 1⟩, 2, true⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(13, .packing (some (3, 1))),
       (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 none),
       (18, .symmetric 18 none)], some ⟨[13, 17], false, 2⟩, 1, true⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(14, .packing (some (3, 1))),
       (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 none),
       (18, .symmetric 18 none)], some ⟨[14, 14, 16], false, 1⟩, 2, true⟩]]⟩

/-- The certificate `small19_23` passes. -/
theorem small19_23_ok : coreOK (smallSetting 19) start finish small19_23 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 16, 17, 18, 19, 20, 21, 22]` with target `1`. -/
def small23_4 : CoreCert :=
  ⟨1, [0, 16, 17, 18, 19, 20, 21, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (20, .packing (some (5, 1))), (21, .packing (some (4, 2)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))),
       (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))),
       (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (18, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))),
       (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(17, .packing (some (3, 1))),
       (18, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))),
       (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(16, .packing (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (20, .packing (some (5, 1))), (21, .packing (some (4, 2))),
       (22, .packing (some (1, 3)))], some ⟨[16, 21], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small23_4` passes. -/
theorem small23_4_ok : coreOK (smallSetting 23) start finish small23_4 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 17, 18, 19, 20, 21, 22]` with target `4`. -/
def small23_5 : CoreCert :=
  ⟨4, [0, 1, 17, 18, 19, 20, 21, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))),
       (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))),
       (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (18, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))),
       (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(17, .packing (some (3, 1))),
       (18, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))),
       (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 4 (some (3, 1))),
       (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))),
       (20, .packing (some (5, 1))), (21, .packing (some (7, 1))),
       (22, .packing (some (1, 3)))], some ⟨[17, 20], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small23_5` passes. -/
theorem small23_5_ok : coreOK (smallSetting 23) start finish small23_5 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 22]` with target `19`. -/
def small23_6 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 22], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1)))], some ⟨[1, 6], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small23_6` passes. -/
theorem small23_6_ok : coreOK (smallSetting 23) start finish small23_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7]` with target `22`. -/
def small23_7 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (7, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))),
       (7, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (7, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (7, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (7, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (4, 2))), (3, .packing (some (5, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (7, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], some ⟨[1, 7], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small23_7` passes. -/
theorem small23_7_ok : coreOK (smallSetting 23) start finish small23_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 10, 11, 12, 13, 23, 24, 25]` with target `16`. -/
def small26_10 : CoreCert :=
  ⟨16, [0, 1, 10, 11, 12, 13, 23, 24, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 none),
       (13, .packing (some (1, 3))), (23, .packing (some (3, 1))),
       (24, .symmetric 5 (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 none),
       (13, .packing (some (1, 3))), (23, .packing (some (3, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 none),
       (13, .packing (some (1, 3))), (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 none),
       (23, .packing (some (3, 1))), (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (13, .packing (some (1, 3))),
       (23, .packing (some (3, 1))), (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (12, .symmetric 10 none), (13, .packing (some (1, 3))),
       (23, .packing (some (3, 1))), (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (11, .packing (some (2, 2))), (12, .symmetric 10 none), (13, .packing (some (1, 3))),
       (23, .packing (some (3, 1))), (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(10, .packing (some (3, 1))),
       (11, .packing (some (2, 2))), (12, .symmetric 10 none), (13, .packing (some (1, 3))),
       (23, .packing (some (3, 1))), (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (3, 1))),
       (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 none),
       (13, .packing (some (1, 3))), (23, .packing (some (3, 1))),
       (24, .symmetric 5 (some (4, 1))),
       (25, .symmetric 10 none)], some ⟨[1, 13], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small26_10` passes. -/
theorem small26_10_ok : coreOK (smallSetting 26) start finish small26_10 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 13, 14, 15, 16, 25]` with target `10`. -/
def small26_11 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 13, 14, 15, 16, 25], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 none),
       (15, .packing (some (2, 2))), (16, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 none),
       (15, .packing (some (2, 2))), (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 none),
       (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (15, .packing (some (2, 2))),
       (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (14, .symmetric 10 none), (15, .packing (some (2, 2))),
       (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (13, .packing (some (1, 3))), (14, .symmetric 10 none), (15, .packing (some (2, 2))),
       (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (3, .packing (some (3, 1))),
       (13, .packing (some (1, 3))), (14, .symmetric 10 none), (15, .packing (some (2, 2))),
       (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 none),
       (15, .packing (some (2, 2))), (16, .packing (some (3, 1))),
       (25, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 none),
       (15, .packing (some (2, 2))), (16, .packing (some (3, 1))),
       (25, .packing (some (3, 1)))], some ⟨[1, 3], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small26_11` passes. -/
theorem small26_11_ok : coreOK (smallSetting 26) start finish small26_11 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 20, 21, 22, 23, 24, 25, 26, 27, 28]` with target `1`. -/
def small29_6 : CoreCert :=
  ⟨1, [0, 20, 21, 22, 23, 24, 25, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 none),
       (26, .packing (some (7, 1))), (27, .packing (some (5, 2)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 none),
       (26, .packing (some (7, 1))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 none),
       (27, .packing (some (5, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (26, .packing (some (7, 1))),
       (27, .packing (some (5, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (25, .symmetric 7 none), (26, .packing (some (7, 1))),
       (27, .packing (some (5, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (24, .packing (some (2, 2))), (25, .symmetric 7 none), (26, .packing (some (7, 1))),
       (27, .packing (some (5, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (23, .packing (some (2, 2))), (24, .packing (some (2, 2))),
       (25, .symmetric 7 none), (26, .packing (some (7, 1))), (27, .packing (some (5, 2))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))),
       (24, .packing (some (2, 2))), (25, .symmetric 7 none), (26, .packing (some (7, 1))),
       (27, .packing (some (5, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(21, .packing (some (3, 1))),
       (22, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))),
       (24, .packing (some (2, 2))), (25, .symmetric 7 none), (26, .packing (some (7, 1))),
       (27, .packing (some (5, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(20, .packing (some (3, 1))),
       (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))),
       (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 none),
       (26, .packing (some (7, 1))), (27, .packing (some (5, 2))),
       (28, .packing (some (1, 3)))], some ⟨[20, 25], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small29_6` passes. -/
theorem small29_6_ok : coreOK (smallSetting 29) start finish small29_6 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 23, 24, 25, 26, 27, 28]` with target `10`. -/
def small29_7 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 23, 24, 25, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (2, 2))), (26, .packing (some (5, 1))),
       (27, .packing (some (7, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (2, 2))), (26, .packing (some (5, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (2, 2))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (25, .packing (some (2, 2))),
       (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))),
       (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))),
       (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (3, .packing (some (3, 1))),
       (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))),
       (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .symmetric 10 none), (2, .symmetric 5 (some (4, 1))),
       (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))),
       (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (7, 1))),
       (28, .packing (some (1, 3)))], some ⟨[1, 3], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small29_7` passes. -/
theorem small29_7_ok : coreOK (smallSetting 29) start finish small29_7 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 26, 27, 28]` with target `19`. -/
def small29_8 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 26, 27, 28], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (26, .packing (some (3, 1))),
       (27, .symmetric 5 (some (4, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (26, .packing (some (3, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))),
       (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))),
       (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))),
       (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))),
       (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))),
       (6, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .symmetric 5 (some (4, 1))),
       (28, .symmetric 10 none)], some ⟨[1, 6], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small29_8` passes. -/
theorem small29_8_ok : coreOK (smallSetting 29) start finish small29_8 = true := by
  decide +kernel

/-- The small-minimum certificate of the core `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]` with target `28`. -/
def small29_9 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))),
       (8, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (6, .packing (some (2, 2))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (6, .packing (some (2, 2))),
       (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))),
       (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (4, .symmetric 7 none), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))),
       (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (3, .packing (some (7, 1))),
       (4, .symmetric 7 none), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))),
       (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(2, .packing (some (5, 2))), (3, .packing (some (7, 1))),
       (4, .symmetric 7 none), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))),
       (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], none, 1, false⟩],
    [⟨NQ.ofFrac 133 440, NQ.ofFrac 7 23, [(1, .packing (some (1, 3))), (2, .packing (some (5, 2))),
       (3, .packing (some (7, 1))), (4, .symmetric 7 none), (5, .packing (some (2, 2))),
       (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))),
       (9, .packing (some (3, 1)))], some ⟨[1, 9], false, 2⟩, 1, true⟩]]⟩

/-- The certificate `small29_9` passes. -/
theorem small29_9_ok : coreOK (smallSetting 29) start finish small29_9 = true := by
  decide +kernel

end Erdos361.Certificates.Row26Widths
