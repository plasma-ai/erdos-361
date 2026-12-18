module

public import Erdos361.Certificates.Row26Left.RatedSettings

/-! # Width certificates at rate 359/1000 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths

def core0_0 : CoreCert :=
  ⟨1, [0, 2, 3, 4], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_0_ok : coreOK (setting 359 1000 13) start finish core0_0 = true := by
  apply direct_ok <;> decide +kernel

def core0_1 : CoreCert :=
  ⟨1, [0, 2, 3, 5], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_1_ok : coreOK (setting 359 1000 13) start finish core0_1 = true := by
  apply direct_ok <;> decide +kernel

def core0_2 : CoreCert :=
  ⟨1, [0, 2, 4, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (3, 1))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (9, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (3, 1))), (9, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1))), (9, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], (some ⟨[2, 4], false, 2⟩), 1, true⟩]]⟩

private theorem core0_2_ok : coreOK (setting 359 1000 13) start finish core0_2 = true := by decide +kernel

def core0_3 : CoreCert :=
  ⟨1, [0, 2, 5, 8], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (3, .packing (some (2, 1))), (5, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core0_3_ok : coreOK (setting 359 1000 13) start finish core0_3 = true := by
  apply direct_ok <;> decide +kernel

def core0_4 : CoreCert :=
  ⟨1, [0, 3, 5, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_4_ok : coreOK (setting 359 1000 13) start finish core0_4 = true := by
  apply direct_ok <;> decide +kernel

def core0_5 : CoreCert :=
  ⟨1, [0, 3, 6, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (6, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (4, 1))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (4, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (6, .packing (some (4, 1))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (6, .packing (some (4, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (4, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 9 (some (7, 1))), (6, .packing (some (4, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1)))], (some ⟨[3, 9, 9], false, 1⟩), 1, true⟩]]⟩

private theorem core0_5_ok : coreOK (setting 359 1000 13) start finish core0_5 = true := by decide +kernel

def core0_6 : CoreCert :=
  ⟨1, [0, 4, 8, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (5, .packing (some (2, 1))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_6_ok : coreOK (setting 359 1000 13) start finish core0_6 = true := by
  apply direct_ok <;> decide +kernel

def core0_7 : CoreCert :=
  ⟨1, [0, 5, 6, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_7_ok : coreOK (setting 359 1000 13) start finish core0_7 = true := by
  apply direct_ok <;> decide +kernel

def core0_8 : CoreCert :=
  ⟨1, [0, 5, 6, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .symmetric 11 (some (8, 1))), (7, .packing (some (2, 1))), (11, .packing (some (2, 1))), (12, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core0_8_ok : coreOK (setting 359 1000 13) start finish core0_8 = true := by
  apply direct_ok <;> decide +kernel

def core0_9 : CoreCert :=
  ⟨1, [0, 5, 8, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (8, .symmetric 5 (some (4, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_9_ok : coreOK (setting 359 1000 13) start finish core0_9 = true := by
  apply direct_ok <;> decide +kernel

def core0_10 : CoreCert :=
  ⟨1, [0, 5, 8, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (8, .packing (some (2, 2))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_10_ok : coreOK (setting 359 1000 13) start finish core0_10 = true := by
  apply direct_ok <;> decide +kernel

def core0_11 : CoreCert :=
  ⟨1, [0, 6, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (5, 1))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_11_ok : coreOK (setting 359 1000 13) start finish core0_11 = true := by
  apply direct_ok <;> decide +kernel

def core0_12 : CoreCert :=
  ⟨1, [0, 6, 11, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 2))), (7, .packing (some (2, 1))), (11, .packing (some (2, 2))), (12, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_12_ok : coreOK (setting 359 1000 13) start finish core0_12 = true := by
  apply direct_ok <;> decide +kernel

def core0_13 : CoreCert :=
  ⟨1, [0, 8, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_13_ok : coreOK (setting 359 1000 13) start finish core0_13 = true := by
  apply direct_ok <;> decide +kernel

def core0_14 : CoreCert :=
  ⟨1, [0, 10, 11, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(10, .symmetric 4 (some (3, 1))), (12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .symmetric 6 (some (5, 1))), (12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (11, .symmetric 6 (some (5, 1))), (12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (5, 1))), (12, .symmetric 12 (some (9, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (5, 1))), (12, .symmetric 12 (some (9, 1)))], (some ⟨[9, 9, 9], true, 0⟩), 2, true⟩]]⟩

private theorem core0_14_ok : coreOK (setting 359 1000 13) start finish core0_14 = true := by decide +kernel

def core0_15 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .symmetric 6 (some (5, 1))), (7, .packing (some (2, 1))), (11, .symmetric 12 (some (9, 1))), (12, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_15_ok : coreOK (setting 359 1000 16) start finish core0_15 = true := by
  apply direct_ok <;> decide +kernel

def core0_16 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_16_ok : coreOK (setting 359 1000 16) start finish core0_16 = true := by
  apply direct_ok <;> decide +kernel

def core0_17 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_17_ok : coreOK (setting 359 1000 16) start finish core0_17 = true := by
  apply direct_ok <;> decide +kernel

def core0_18 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_18_ok : coreOK (setting 359 1000 16) start finish core0_18 = true := by
  apply direct_ok <;> decide +kernel

def core0_19 : CoreCert :=
  ⟨4, [0, 1, 5, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_19_ok : coreOK (setting 359 1000 16) start finish core0_19 = true := by
  apply direct_ok <;> decide +kernel

def core0_20 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (4, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_20_ok : coreOK (setting 359 1000 16) start finish core0_20 = true := by
  apply direct_ok <;> decide +kernel

def core0_21 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (2, 2))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_21_ok : coreOK (setting 359 1000 16) start finish core0_21 = true := by
  apply direct_ok <;> decide +kernel

def core0_22 : CoreCert :=
  ⟨4, [0, 1, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_22_ok : coreOK (setting 359 1000 16) start finish core0_22 = true := by
  apply direct_ok <;> decide +kernel

def core0_23 : CoreCert :=
  ⟨4, [0, 1, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_23_ok : coreOK (setting 359 1000 16) start finish core0_23 = true := by
  apply direct_ok <;> decide +kernel

def core0_24 : CoreCert :=
  ⟨4, [0, 1, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core0_24_ok : coreOK (setting 359 1000 16) start finish core0_24 = true := by
  apply direct_ok <;> decide +kernel

def core0_25 : CoreCert :=
  ⟨4, [0, 1, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_25_ok : coreOK (setting 359 1000 16) start finish core0_25 = true := by
  apply direct_ok <;> decide +kernel

def core0_26 : CoreCert :=
  ⟨4, [0, 1, 9, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_26_ok : coreOK (setting 359 1000 16) start finish core0_26 = true := by
  apply direct_ok <;> decide +kernel

def core0_27 : CoreCert :=
  ⟨4, [0, 1, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_27_ok : coreOK (setting 359 1000 16) start finish core0_27 = true := by
  apply direct_ok <;> decide +kernel

def core0_28 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .symmetric 6 (some (5, 1))), (15, .symmetric 12 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core0_28_ok : coreOK (setting 359 1000 16) start finish core0_28 = true := by
  apply direct_ok <;> decide +kernel

def core0_29 : CoreCert :=
  ⟨4, [0, 3, 5, 6, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_29_ok : coreOK (setting 359 1000 16) start finish core0_29 = true := by
  apply direct_ok <;> decide +kernel

def core0_30 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_30_ok : coreOK (setting 359 1000 16) start finish core0_30 = true := by
  apply direct_ok <;> decide +kernel

def core0_31 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_31_ok : coreOK (setting 359 1000 16) start finish core0_31 = true := by
  apply direct_ok <;> decide +kernel

def core0_32 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_32_ok : coreOK (setting 359 1000 16) start finish core0_32 = true := by
  apply direct_ok <;> decide +kernel

def core0_33 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_33_ok : coreOK (setting 359 1000 16) start finish core0_33 = true := by
  apply direct_ok <;> decide +kernel

def core0_34 : CoreCert :=
  ⟨4, [0, 3, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_34_ok : coreOK (setting 359 1000 16) start finish core0_34 = true := by
  apply direct_ok <;> decide +kernel

def core0_35 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 12 (some (9, 1))), (6, .symmetric 6 (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_35_ok : coreOK (setting 359 1000 16) start finish core0_35 = true := by
  apply direct_ok <;> decide +kernel

def core0_36 : CoreCert :=
  ⟨4, [0, 3, 7, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_36_ok : coreOK (setting 359 1000 16) start finish core0_36 = true := by
  apply direct_ok <;> decide +kernel

def core0_37 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing none)], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (8, .packing none)], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing none)], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing none), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing none), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none)], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (8, .packing none), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing none), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing none), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, true⟩]]⟩

private theorem core0_37_ok : coreOK (setting 359 1000 16) start finish core0_37 = true := by decide +kernel

def core0_38 : CoreCert :=
  ⟨4, [0, 3, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (2, 2))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_38_ok : coreOK (setting 359 1000 16) start finish core0_38 = true := by
  apply direct_ok <;> decide +kernel

def core0_39 : CoreCert :=
  ⟨4, [0, 3, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_39_ok : coreOK (setting 359 1000 16) start finish core0_39 = true := by
  apply direct_ok <;> decide +kernel

def core0_40 : CoreCert :=
  ⟨4, [0, 3, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_40_ok : coreOK (setting 359 1000 16) start finish core0_40 = true := by
  apply direct_ok <;> decide +kernel

def core0_41 : CoreCert :=
  ⟨4, [0, 5, 6, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (5, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_41_ok : coreOK (setting 359 1000 16) start finish core0_41 = true := by
  apply direct_ok <;> decide +kernel

def core0_42 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 12 (some (9, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (14, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_42_ok : coreOK (setting 359 1000 16) start finish core0_42 = true := by
  apply direct_ok <;> decide +kernel

def core0_43 : CoreCert :=
  ⟨4, [0, 5, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (4, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_43_ok : coreOK (setting 359 1000 16) start finish core0_43 = true := by
  apply direct_ok <;> decide +kernel

def core0_44 : CoreCert :=
  ⟨4, [0, 7, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_44_ok : coreOK (setting 359 1000 16) start finish core0_44 = true := by
  apply direct_ok <;> decide +kernel

def core0_45 : CoreCert :=
  ⟨8, [0, 1, 2, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (9, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_45_ok : coreOK (setting 359 1000 16) start finish core0_45 = true := by
  apply direct_ok <;> decide +kernel

def core0_46 : CoreCert :=
  ⟨8, [0, 1, 2, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (1, 3))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_46_ok : coreOK (setting 359 1000 16) start finish core0_46 = true := by
  apply direct_ok <;> decide +kernel

def core0_47 : CoreCert :=
  ⟨8, [0, 1, 2, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core0_47_ok : coreOK (setting 359 1000 16) start finish core0_47 = true := by
  apply direct_ok <;> decide +kernel

def core0_48 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_48_ok : coreOK (setting 359 1000 16) start finish core0_48 = true := by
  apply direct_ok <;> decide +kernel

def core0_49 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_49_ok : coreOK (setting 359 1000 16) start finish core0_49 = true := by
  apply direct_ok <;> decide +kernel

def core0_50 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_50_ok : coreOK (setting 359 1000 16) start finish core0_50 = true := by
  apply direct_ok <;> decide +kernel

def core0_51 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_51_ok : coreOK (setting 359 1000 16) start finish core0_51 = true := by
  apply direct_ok <;> decide +kernel

def core0_52 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_52_ok : coreOK (setting 359 1000 16) start finish core0_52 = true := by
  apply direct_ok <;> decide +kernel

def core0_53 : CoreCert :=
  ⟨8, [0, 1, 3, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_53_ok : coreOK (setting 359 1000 16) start finish core0_53 = true := by
  apply direct_ok <;> decide +kernel

def core0_54 : CoreCert :=
  ⟨8, [0, 1, 3, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_54_ok : coreOK (setting 359 1000 16) start finish core0_54 = true := by
  apply direct_ok <;> decide +kernel

def core0_55 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_55_ok : coreOK (setting 359 1000 16) start finish core0_55 = true := by
  apply direct_ok <;> decide +kernel

def core0_56 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .packing (some (2, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .packing (some (2, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_56_ok : coreOK (setting 359 1000 16) start finish core0_56 = true := by
  apply direct_ok <;> decide +kernel

def core0_57 : CoreCert :=
  ⟨8, [0, 1, 5, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .symmetric 8 (some (1, 3))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_57_ok : coreOK (setting 359 1000 16) start finish core0_57 = true := by
  apply direct_ok <;> decide +kernel

def core0_58 : CoreCert :=
  ⟨8, [0, 1, 5, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_58_ok : coreOK (setting 359 1000 16) start finish core0_58 = true := by
  apply direct_ok <;> decide +kernel

def core0_59 : CoreCert :=
  ⟨8, [0, 1, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_59_ok : coreOK (setting 359 1000 16) start finish core0_59 = true := by
  apply direct_ok <;> decide +kernel

def core0_60 : CoreCert :=
  ⟨8, [0, 1, 9, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_60_ok : coreOK (setting 359 1000 16) start finish core0_60 = true := by
  apply direct_ok <;> decide +kernel

def core0_61 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 8 (some (1, 3))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_61_ok : coreOK (setting 359 1000 16) start finish core0_61 = true := by
  apply direct_ok <;> decide +kernel

def core0_62 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_62_ok : coreOK (setting 359 1000 16) start finish core0_62 = true := by
  apply direct_ok <;> decide +kernel

def core0_63 : CoreCert :=
  ⟨8, [0, 2, 5, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (7, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_63_ok : coreOK (setting 359 1000 16) start finish core0_63 = true := by
  apply direct_ok <;> decide +kernel

def core0_64 : CoreCert :=
  ⟨8, [0, 2, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_64_ok : coreOK (setting 359 1000 16) start finish core0_64 = true := by
  apply direct_ok <;> decide +kernel

def core0_65 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 1))), (7, .symmetric 8 (some (6, 1))), (9, .symmetric 8 (some (6, 1))), (11, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_65_ok : coreOK (setting 359 1000 16) start finish core0_65 = true := by
  apply direct_ok <;> decide +kernel

def core0_66 : CoreCert :=
  ⟨8, [0, 3, 6, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (1, 3))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (2, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_66_ok : coreOK (setting 359 1000 16) start finish core0_66 = true := by
  apply direct_ok <;> decide +kernel

def core0_67 : CoreCert :=
  ⟨8, [0, 3, 6, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 1))), (9, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core0_67_ok : coreOK (setting 359 1000 16) start finish core0_67 = true := by
  apply direct_ok <;> decide +kernel

def core0_68 : CoreCert :=
  ⟨8, [0, 3, 6, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (9, .packing (some (2, 1))), (11, .symmetric 8 (some (6, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_68_ok : coreOK (setting 359 1000 16) start finish core0_68 = true := by
  apply direct_ok <;> decide +kernel

def core0_69 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_69_ok : coreOK (setting 359 1000 16) start finish core0_69 = true := by
  apply direct_ok <;> decide +kernel

def core0_70 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_70_ok : coreOK (setting 359 1000 16) start finish core0_70 = true := by
  apply direct_ok <;> decide +kernel

def core0_71 : CoreCert :=
  ⟨8, [0, 3, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .packing (some (2, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_71_ok : coreOK (setting 359 1000 16) start finish core0_71 = true := by
  apply direct_ok <;> decide +kernel

def core0_72 : CoreCert :=
  ⟨8, [0, 3, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_72_ok : coreOK (setting 359 1000 16) start finish core0_72 = true := by
  apply direct_ok <;> decide +kernel

def core0_73 : CoreCert :=
  ⟨8, [0, 3, 9, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (2, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_73_ok : coreOK (setting 359 1000 16) start finish core0_73 = true := by
  apply direct_ok <;> decide +kernel

def core0_74 : CoreCert :=
  ⟨8, [0, 3, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_74_ok : coreOK (setting 359 1000 16) start finish core0_74 = true := by
  apply direct_ok <;> decide +kernel

def core0_75 : CoreCert :=
  ⟨8, [0, 5, 6, 7, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_75_ok : coreOK (setting 359 1000 16) start finish core0_75 = true := by
  apply direct_ok <;> decide +kernel

def core0_76 : CoreCert :=
  ⟨8, [0, 5, 6, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_76_ok : coreOK (setting 359 1000 16) start finish core0_76 = true := by
  apply direct_ok <;> decide +kernel

def core0_77 : CoreCert :=
  ⟨8, [0, 5, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (1, 3))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_77_ok : coreOK (setting 359 1000 16) start finish core0_77 = true := by
  apply direct_ok <;> decide +kernel

def core0_78 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_78_ok : coreOK (setting 359 1000 16) start finish core0_78 = true := by
  apply direct_ok <;> decide +kernel

def core0_79 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_79_ok : coreOK (setting 359 1000 16) start finish core0_79 = true := by
  apply direct_ok <;> decide +kernel

def core0_80 : CoreCert :=
  ⟨8, [0, 5, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_80_ok : coreOK (setting 359 1000 16) start finish core0_80 = true := by
  apply direct_ok <;> decide +kernel

def core0_81 : CoreCert :=
  ⟨8, [0, 5, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_81_ok : coreOK (setting 359 1000 16) start finish core0_81 = true := by
  apply direct_ok <;> decide +kernel

def core0_82 : CoreCert :=
  ⟨8, [0, 6, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_82_ok : coreOK (setting 359 1000 16) start finish core0_82 = true := by
  apply direct_ok <;> decide +kernel

def core0_83 : CoreCert :=
  ⟨8, [0, 6, 7, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (6, .symmetric 4 (some (3, 1))), (7, .symmetric 8 (some (6, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core0_83_ok : coreOK (setting 359 1000 16) start finish core0_83 = true := by
  apply direct_ok <;> decide +kernel

def core0_84 : CoreCert :=
  ⟨8, [0, 7, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (7, .symmetric 8 (some (1, 3))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_84_ok : coreOK (setting 359 1000 16) start finish core0_84 = true := by
  apply direct_ok <;> decide +kernel

def core0_85 : CoreCert :=
  ⟨1, [0, 12, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (14, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (4, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (14, .packing (some (4, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .packing (some (4, 1))), (15, .symmetric 8 (some (6, 1))), (16, .symmetric 16 (some (11, 1)))], (some ⟨[12, 12, 15], false, 1⟩), 2, true⟩]]⟩

private theorem core0_85_ok : coreOK (setting 359 1000 17) start finish core0_85 = true := by decide +kernel

def core0_86 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (5, 1))), (16, .symmetric 13 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core0_86_ok : coreOK (setting 359 1000 17) start finish core0_86 = true := by
  apply direct_ok <;> decide +kernel

def core0_87 : CoreCert :=
  ⟨7, [0, 1, 2, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1))), (16, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core0_87_ok : coreOK (setting 359 1000 17) start finish core0_87 = true := by
  apply direct_ok <;> decide +kernel

def core0_88 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_88_ok : coreOK (setting 359 1000 17) start finish core0_88 = true := by
  apply direct_ok <;> decide +kernel

def core0_89 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (9, 1))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_89_ok : coreOK (setting 359 1000 17) start finish core0_89 = true := by
  apply direct_ok <;> decide +kernel

def core0_90 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (3, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (3, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1)))], (some ⟨[1, 5, 5], false, 1⟩), 1, true⟩]]⟩

private theorem core0_90_ok : coreOK (setting 359 1000 17) start finish core0_90 = true := by decide +kernel

def core0_91 : CoreCert :=
  ⟨6, [0, 1, 9, 10, 11, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (1, 3))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_91_ok : coreOK (setting 359 1000 18) start finish core0_91 = true := by
  apply direct_ok <;> decide +kernel

def core0_92 : CoreCert :=
  ⟨6, [0, 4, 5, 9, 13, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (9, .packing (some (1, 3))), (13, .packing (some (2, 2))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_92_ok : coreOK (setting 359 1000 18) start finish core0_92 = true := by
  apply direct_ok <;> decide +kernel

def core0_93 : CoreCert :=
  ⟨6, [0, 5, 7, 9, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_93_ok : coreOK (setting 359 1000 18) start finish core0_93 = true := by
  apply direct_ok <;> decide +kernel

def core0_94 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 6], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_94_ok : coreOK (setting 359 1000 19) start finish core0_94 = true := by
  apply direct_ok <;> decide +kernel

def core0_95 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_95_ok : coreOK (setting 359 1000 19) start finish core0_95 = true := by
  apply direct_ok <;> decide +kernel

def core0_96 : CoreCert :=
  ⟨1, [0, 2, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (11, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_96_ok : coreOK (setting 359 1000 19) start finish core0_96 = true := by
  apply direct_ok <;> decide +kernel

def core0_97 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_97_ok : coreOK (setting 359 1000 19) start finish core0_97 = true := by
  apply direct_ok <;> decide +kernel

def core0_98 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 15, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (4, 1))), (17, .symmetric 9 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core0_98_ok : coreOK (setting 359 1000 19) start finish core0_98 = true := by
  apply direct_ok <;> decide +kernel

def core0_99 : CoreCert :=
  ⟨1, [0, 2, 5, 7, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 11 (some (8, 1))), (9, .packing (some (2, 1))), (12, .symmetric 8 (some (6, 1))), (14, .packing (some (4, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_99_ok : coreOK (setting 359 1000 19) start finish core0_99 = true := by
  apply direct_ok <;> decide +kernel

def core0_100 : CoreCert :=
  ⟨1, [0, 2, 7, 8, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (8, .packing (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_100_ok : coreOK (setting 359 1000 19) start finish core0_100 = true := by
  apply direct_ok <;> decide +kernel

def core0_101 : CoreCert :=
  ⟨1, [0, 2, 7, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (2, 1))), (12, .packing (some (2, 2))), (14, .packing (some (4, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_101_ok : coreOK (setting 359 1000 19) start finish core0_101 = true := by
  apply direct_ok <;> decide +kernel

def core0_102 : CoreCert :=
  ⟨1, [0, 3, 4, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 5 (some (4, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 1))), (11, .symmetric 7 (some (5, 1))), (15, .symmetric 14 (some (10, 1))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_102_ok : coreOK (setting 359 1000 19) start finish core0_102 = true := by
  apply direct_ok <;> decide +kernel

def core0_103 : CoreCert :=
  ⟨1, [0, 3, 5, 8, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .symmetric 12 (some (9, 1))), (11, .symmetric 7 (some (5, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_103_ok : coreOK (setting 359 1000 19) start finish core0_103 = true := by
  apply direct_ok <;> decide +kernel

def core0_104 : CoreCert :=
  ⟨1, [0, 3, 6, 9, 12, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))), (9, .packing (some (3, 1))), (10, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_104_ok : coreOK (setting 359 1000 19) start finish core0_104 = true := by
  apply direct_ok <;> decide +kernel

def core0_105 : CoreCert :=
  ⟨1, [0, 3, 7, 8, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (11, .symmetric 7 (some (5, 1))), (15, .packing (some (1, 3))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_105_ok : coreOK (setting 359 1000 19) start finish core0_105 = true := by
  apply direct_ok <;> decide +kernel

def core0_106 : CoreCert :=
  ⟨1, [0, 4, 5, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 1))), (9, .packing (some (6, 1))), (13, .packing (some (3, 1))), (14, .symmetric 15 (some (11, 1))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_106_ok : coreOK (setting 359 1000 19) start finish core0_106 = true := by
  apply direct_ok <;> decide +kernel

def core0_107 : CoreCert :=
  ⟨1, [0, 4, 7, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (7, .packing (some (3, 1))), (8, .packing (some (2, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_107_ok : coreOK (setting 359 1000 19) start finish core0_107 = true := by
  apply direct_ok <;> decide +kernel

def core0_108 : CoreCert :=
  ⟨1, [0, 5, 6, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (1, 3))), (7, .packing (some (2, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (3, 1))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_108_ok : coreOK (setting 359 1000 19) start finish core0_108 = true := by
  apply direct_ok <;> decide +kernel

def core0_109 : CoreCert :=
  ⟨1, [0, 5, 7, 9, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .symmetric 8 (some (1, 3))), (14, .packing (some (5, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_109_ok : coreOK (setting 359 1000 19) start finish core0_109 = true := by
  apply direct_ok <;> decide +kernel

def core0_110 : CoreCert :=
  ⟨1, [0, 5, 7, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_110_ok : coreOK (setting 359 1000 19) start finish core0_110 = true := by
  apply direct_ok <;> decide +kernel

def core0_111 : CoreCert :=
  ⟨1, [0, 5, 8, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (9, .packing (some (1, 3))), (14, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_111_ok : coreOK (setting 359 1000 19) start finish core0_111 = true := by
  apply direct_ok <;> decide +kernel

def core0_112 : CoreCert :=
  ⟨1, [0, 7, 8, 9, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (4, 1))), (9, .packing (some (2, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 1))), (17, .packing (some (3, 1))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_112_ok : coreOK (setting 359 1000 19) start finish core0_112 = true := by
  apply direct_ok <;> decide +kernel

def core0_113 : CoreCert :=
  ⟨1, [0, 7, 8, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_113_ok : coreOK (setting 359 1000 19) start finish core0_113 = true := by
  apply direct_ok <;> decide +kernel

def core0_114 : CoreCert :=
  ⟨1, [0, 7, 9, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .packing (some (2, 2))), (14, .packing (some (5, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_114_ok : coreOK (setting 359 1000 19) start finish core0_114 = true := by
  apply direct_ok <;> decide +kernel

def core0_115 : CoreCert :=
  ⟨1, [0, 8, 9, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_115_ok : coreOK (setting 359 1000 19) start finish core0_115 = true := by
  apply direct_ok <;> decide +kernel

def core0_116 : CoreCert :=
  ⟨1, [0, 12, 14, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (2, 2))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_116_ok : coreOK (setting 359 1000 19) start finish core0_116 = true := by
  apply direct_ok <;> decide +kernel

def core0_117 : CoreCert :=
  ⟨1, [0, 14, 15, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (2, 2))), (16, .symmetric 6 (some (5, 1))), (17, .symmetric 9 (some (4, 2))), (18, .symmetric 18 (some (13, 1)))], (some ⟨[13, 17], false, 2⟩), 1, true⟩]]⟩

private theorem core0_117_ok : coreOK (setting 359 1000 19) start finish core0_117 = true := by decide +kernel

def core0_118 : CoreCert :=
  ⟨1, [0, 16, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))), (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_118_ok : coreOK (setting 359 1000 23) start finish core0_118 = true := by
  apply direct_ok <;> decide +kernel

def core0_119 : CoreCert :=
  ⟨4, [0, 1, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (2, 2))), (20, .packing (some (5, 1))), (21, .packing (some (4, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_119_ok : coreOK (setting 359 1000 23) start finish core0_119 = true := by
  apply direct_ok <;> decide +kernel

def core0_120 : CoreCert :=
  ⟨7, [0, 1, 2, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (20, .packing (some (2, 2))), (21, .packing (some (3, 2))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_120_ok : coreOK (setting 359 1000 23) start finish core0_120 = true := by
  apply direct_ok <;> decide +kernel

def core0_121 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_121_ok : coreOK (setting 359 1000 23) start finish core0_121 = true := by
  apply direct_ok <;> decide +kernel

def core0_122 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .symmetric 5 (some (2, 2))), (22, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core0_122_ok : coreOK (setting 359 1000 23) start finish core0_122 = true := by
  apply direct_ok <;> decide +kernel

def core0_123 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_123_ok : coreOK (setting 359 1000 23) start finish core0_123 = true := by
  apply direct_ok <;> decide +kernel

def core0_124 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_124_ok : coreOK (setting 359 1000 23) start finish core0_124 = true := by
  apply direct_ok <;> decide +kernel

def core0_125 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_125_ok : coreOK (setting 359 1000 23) start finish core0_125 = true := by
  apply direct_ok <;> decide +kernel

def core0_126 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_126_ok : coreOK (setting 359 1000 24) start finish core0_126 = true := by
  apply direct_ok <;> decide +kernel

def core0_127 : CoreCert :=
  ⟨12, [0, 2, 7, 9, 14, 16, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (16, .packing (some (2, 2))), (19, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_127_ok : coreOK (setting 359 1000 24) start finish core0_127 = true := by
  apply direct_ok <;> decide +kernel

def core0_128 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 15, 17, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (8, .packing (some (2, 2))), (10, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (17, .packing (some (1, 3))), (22, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_128_ok : coreOK (setting 359 1000 24) start finish core0_128 = true := by
  apply direct_ok <;> decide +kernel

def core0_129 : CoreCert :=
  ⟨12, [0, 8, 9, 10, 11, 21, 22, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (11, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 2))), (23, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_129_ok : coreOK (setting 359 1000 24) start finish core0_129 = true := by
  apply direct_ok <;> decide +kernel

def core0_130 : CoreCert :=
  ⟨5, [0, 1, 6, 7, 8, 13, 19, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (6, .symmetric 5 (some (4, 1))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (12, .packing (some (2, 1))), (13, .packing (some (3, 2))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_130_ok : coreOK (setting 359 1000 25) start finish core0_130 = true := by
  apply direct_ok <;> decide +kernel

def core0_131 : CoreCert :=
  ⟨5, [0, 1, 6, 7, 13, 14, 19, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (6, .symmetric 5 (some (4, 1))), (7, .packing (some (3, 2))), (8, .packing (some (2, 1))), (12, .packing (some (2, 1))), (13, .packing (some (1, 3))), (14, .packing (some (3, 1))), (19, .packing (some (2, 3))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_131_ok : coreOK (setting 359 1000 25) start finish core0_131 = true := by
  apply direct_ok <;> decide +kernel

def core0_132 : CoreCert :=
  ⟨5, [0, 1, 7, 8, 12, 13, 19, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (12, .packing (some (3, 1))), (13, .packing (some (3, 2))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_132_ok : coreOK (setting 359 1000 25) start finish core0_132 = true := by
  apply direct_ok <;> decide +kernel

def core0_133 : CoreCert :=
  ⟨5, [0, 1, 7, 12, 13, 14, 19, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (7, .packing (some (3, 2))), (8, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_133_ok : coreOK (setting 359 1000 25) start finish core0_133 = true := by
  apply direct_ok <;> decide +kernel

def core0_134 : CoreCert :=
  ⟨5, [0, 1, 8, 9, 16, 17, 18, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 5 (some (4, 1))), (2, .packing (some (2, 1))), (8, .packing (some (1, 3))), (9, .packing (some (6, 1))), (10, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .symmetric 15 (some (11, 1))), (18, .packing (some (3, 1))), (24, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_134_ok : coreOK (setting 359 1000 25) start finish core0_134 = true := by
  apply direct_ok <;> decide +kernel

def core0_135 : CoreCert :=
  ⟨5, [0, 1, 11, 12, 13, 14, 23, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (10, .packing (some (3, 1))), (11, .symmetric 5 (some (4, 1))), (12, .symmetric 15 (some (11, 1))), (13, .packing (some (1, 3))), (14, .packing (some (3, 1))), (22, .packing (some (2, 1))), (23, .packing (some (3, 1))), (24, .packing (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core0_135_ok : coreOK (setting 359 1000 25) start finish core0_135 = true := by
  apply direct_ok <;> decide +kernel

def core0_136 : CoreCert :=
  ⟨5, [0, 1, 12, 13, 14, 22, 23, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (12, .packing (some (3, 2))), (13, .packing (some (1, 3))), (14, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (2, 2))), (24, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_136_ok : coreOK (setting 359 1000 25) start finish core0_136 = true := by
  apply direct_ok <;> decide +kernel

def core0_137 : CoreCert :=
  ⟨5, [0, 1, 18, 20, 21, 22, 23, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 5 (some (4, 1))), (2, .packing (some (2, 1))), (18, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (2, 2))), (22, .packing (some (2, 2))), (23, .packing (some (3, 2))), (24, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_137_ok : coreOK (setting 359 1000 25) start finish core0_137 = true := by
  apply direct_ok <;> decide +kernel

def core0_138 : CoreCert :=
  ⟨5, [0, 1, 19, 20, 21, 22, 23, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 5 (some (4, 1))), (2, .packing (some (2, 1))), (18, .packing (some (2, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (1, 3))), (24, .packing (some (2, 3)))], none, 1, false⟩]]⟩

private theorem core0_138_ok : coreOK (setting 359 1000 25) start finish core0_138 = true := by
  apply direct_ok <;> decide +kernel

def core0_139 : CoreCert :=
  ⟨5, [0, 2, 4, 6, 8, 19, 21, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 15 (some (11, 1))), (4, .packing (some (6, 1))), (6, .symmetric 5 (some (4, 1))), (8, .packing (some (3, 1))), (10, .packing (some (3, 1))), (12, .packing (some (2, 1))), (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_139_ok : coreOK (setting 359 1000 25) start finish core0_139 = true := by
  apply direct_ok <;> decide +kernel

def core0_140 : CoreCert :=
  ⟨5, [0, 2, 4, 7, 9, 11, 18, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (2, 1))), (18, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_140_ok : coreOK (setting 359 1000 25) start finish core0_140 = true := by
  apply direct_ok <;> decide +kernel

def core0_141 : CoreCert :=
  ⟨5, [0, 2, 4, 8, 12, 19, 21, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (1, 3))), (8, .packing (some (2, 2))), (12, .packing (some (3, 1))), (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_141_ok : coreOK (setting 359 1000 25) start finish core0_141 = true := by
  apply direct_ok <;> decide +kernel

def core0_142 : CoreCert :=
  ⟨5, [0, 2, 4, 9, 11, 16, 18, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))), (7, .packing (some (2, 1))), (9, .packing (some (2, 3))), (11, .packing (some (2, 2))), (13, .packing (some (2, 1))), (16, .symmetric 5 (some (4, 1))), (18, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_142_ok : coreOK (setting 359 1000 25) start finish core0_142 = true := by
  apply direct_ok <;> decide +kernel

def core0_143 : CoreCert :=
  ⟨5, [0, 2, 7, 9, 11, 13, 18, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (2, 2))), (18, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_143_ok : coreOK (setting 359 1000 25) start finish core0_143 = true := by
  apply direct_ok <;> decide +kernel

def core0_144 : CoreCert :=
  ⟨5, [0, 2, 8, 9, 16, 17, 18, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (8, .packing (some (1, 3))), (9, .packing (some (1, 3))), (16, .packing (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (2, 2))), (24, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_144_ok : coreOK (setting 359 1000 25) start finish core0_144 = true := by
  apply direct_ok <;> decide +kernel

def core0_145 : CoreCert :=
  ⟨5, [0, 2, 9, 11, 13, 16, 18, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (2, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (3, 1))), (16, .symmetric 5 (some (4, 1))), (18, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_145_ok : coreOK (setting 359 1000 25) start finish core0_145 = true := by
  apply direct_ok <;> decide +kernel

def core0_146 : CoreCert :=
  ⟨5, [0, 2, 18, 20, 21, 22, 23, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (18, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (2, 2))), (22, .packing (some (2, 2))), (23, .packing (some (3, 2))), (24, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_146_ok : coreOK (setting 359 1000 25) start finish core0_146 = true := by
  apply direct_ok <;> decide +kernel

def core0_147 : CoreCert :=
  ⟨5, [0, 2, 19, 20, 21, 22, 23, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (18, .packing (some (2, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (1, 3))), (24, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_147_ok : coreOK (setting 359 1000 25) start finish core0_147 = true := by
  apply direct_ok <;> decide +kernel

def core0_148 : CoreCert :=
  ⟨5, [0, 3, 4, 7, 11, 14, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (7, .packing (some (3, 2))), (11, .packing (some (2, 2))), (14, .packing (some (1, 3))), (17, .packing (some (3, 1))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_148_ok : coreOK (setting 359 1000 25) start finish core0_148 = true := by
  apply direct_ok <;> decide +kernel

def core0_149 : CoreCert :=
  ⟨5, [0, 3, 4, 7, 11, 14, 18, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (7, .symmetric 15 (some (11, 1))), (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (14, .packing (some (6, 1))), (17, .packing (some (2, 1))), (18, .packing (some (1, 3))), (21, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core0_149_ok : coreOK (setting 359 1000 25) start finish core0_149 = true := by
  apply direct_ok <;> decide +kernel

def core0_150 : CoreCert :=
  ⟨5, [0, 3, 4, 8, 12, 16, 17, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (4, .packing (some (1, 3))), (8, .packing (some (3, 2))), (12, .packing (some (2, 2))), (16, .packing (some (2, 2))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_150_ok : coreOK (setting 359 1000 25) start finish core0_150 = true := by
  apply direct_ok <;> decide +kernel

def core0_151 : CoreCert :=
  ⟨5, [0, 3, 4, 8, 12, 16, 20, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .packing (some (1, 3))), (8, .packing (some (3, 2))), (12, .packing (some (2, 2))), (16, .packing (some (2, 2))), (17, .packing (some (2, 1))), (20, .symmetric 4 (some (3, 1))), (21, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core0_151_ok : coreOK (setting 359 1000 25) start finish core0_151 = true := by
  apply direct_ok <;> decide +kernel

def core0_152 : CoreCert :=
  ⟨5, [0, 3, 6, 7, 9, 13, 19, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2))), (19, .packing (some (1, 3))), (22, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_152_ok : coreOK (setting 359 1000 25) start finish core0_152 = true := by
  apply direct_ok <;> decide +kernel

def core0_153 : CoreCert :=
  ⟨5, [0, 3, 6, 9, 11, 14, 17, 20], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (2, 2))), (9, .packing (some (3, 1))), (11, .symmetric 5 (some (4, 1))), (14, .packing (some (2, 3))), (17, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 1))), (23, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_153_ok : coreOK (setting 359 1000 25) start finish core0_153 = true := by
  apply direct_ok <;> decide +kernel

def core0_154 : CoreCert :=
  ⟨5, [0, 3, 6, 9, 13, 16, 19, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (2, 2))), (7, .packing (some (2, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (13, .packing (some (3, 1))), (16, .symmetric 5 (some (4, 1))), (19, .packing (some (6, 1))), (22, .symmetric 15 (some (11, 1)))], none, 1, false⟩]]⟩

private theorem core0_154_ok : coreOK (setting 359 1000 25) start finish core0_154 = true := by
  apply direct_ok <;> decide +kernel

def core0_155 : CoreCert :=
  ⟨5, [0, 3, 6, 9, 14, 17, 20, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (2, 2))), (9, .packing (some (3, 1))), (14, .packing (some (1, 3))), (17, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core0_155_ok : coreOK (setting 359 1000 25) start finish core0_155 = true := by
  apply direct_ok <;> decide +kernel

def core0_156 : CoreCert :=
  ⟨5, [0, 3, 6, 11, 14, 17, 20, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 2))), (6, .packing (some (2, 2))), (11, .symmetric 5 (some (4, 1))), (14, .packing (some (1, 3))), (17, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 1))), (23, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_156_ok : coreOK (setting 359 1000 25) start finish core0_156 = true := by
  apply direct_ok <;> decide +kernel

def core0_157 : CoreCert :=
  ⟨5, [0, 3, 6, 14, 17, 20, 22, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 2))), (6, .packing (some (2, 2))), (14, .packing (some (1, 3))), (17, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_157_ok : coreOK (setting 359 1000 25) start finish core0_157 = true := by
  apply direct_ok <;> decide +kernel

def core0_158 : CoreCert :=
  ⟨5, [0, 4, 8, 12, 16, 17, 20, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 1))), (4, .packing (some (1, 3))), (8, .packing (some (1, 3))), (12, .packing (some (3, 2))), (16, .packing (some (2, 2))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_158_ok : coreOK (setting 359 1000 25) start finish core0_158 = true := by
  apply direct_ok <;> decide +kernel

def core0_159 : CoreCert :=
  ⟨5, [0, 4, 8, 12, 16, 20, 21, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 1))), (4, .packing (some (2, 3))), (8, .packing (some (1, 3))), (12, .packing (some (3, 2))), (16, .packing (some (2, 2))), (17, .packing (some (2, 1))), (20, .symmetric 4 (some (3, 1))), (21, .symmetric 5 (some (4, 1))), (24, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_159_ok : coreOK (setting 359 1000 25) start finish core0_159 = true := by
  apply direct_ok <;> decide +kernel

def core0_160 : CoreCert :=
  ⟨2, [0, 3, 5, 7, 10, 12, 17, 19, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (5, 1))), (7, .symmetric 4 (some (3, 1))), (10, .packing (some (3, 1))), (12, .packing (some (4, 2))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (24, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_160_ok : coreOK (setting 359 1000 26) start finish core0_160 = true := by
  apply direct_ok <;> decide +kernel

def core0_161 : CoreCert :=
  ⟨4, [0, 1, 11, 12, 13, 14, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (1, 3))), (14, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (2, 2))), (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core0_161_ok : coreOK (setting 359 1000 26) start finish core0_161 = true := by
  apply direct_ok <;> decide +kernel

def core0_162 : CoreCert :=
  ⟨6, [0, 1, 11, 12, 13, 14, 15, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .symmetric 7 (some (5, 1))), (13, .packing (some (1, 3))), (14, .packing (some (2, 2))), (15, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_162_ok : coreOK (setting 359 1000 26) start finish core0_162 = true := by
  apply direct_ok <;> decide +kernel

def core0_163 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9, 12, 14, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (12, .symmetric 5 (some (2, 2))), (14, .packing (some (3, 2))), (19, .symmetric 10 (some (4, 2))), (21, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_163_ok : coreOK (setting 359 1000 26) start finish core0_163 = true := by
  apply direct_ok <;> decide +kernel

def core0_164 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 13, 14, 15, 16, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 (some (4, 2))), (15, .packing (some (2, 2))), (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_164_ok : coreOK (setting 359 1000 26) start finish core0_164 = true := by
  apply direct_ok <;> decide +kernel

def core0_165 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (4, 2))), (15, .packing (some (2, 2))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_165_ok : coreOK (setting 359 1000 26) start finish core0_165 = true := by
  apply direct_ok <;> decide +kernel

def core0_166 : CoreCert :=
  ⟨14, [0, 9, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (4, 2))), (13, .packing (some (1, 3))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (2, 2))), (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core0_166_ok : coreOK (setting 359 1000 26) start finish core0_166 = true := by
  apply direct_ok <;> decide +kernel

def core0_167 : CoreCert :=
  ⟨16, [0, 1, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 (some (4, 2))), (13, .packing (some (1, 3))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core0_167_ok : coreOK (setting 359 1000 26) start finish core0_167 = true := by
  apply direct_ok <;> decide +kernel

def core0_168 : CoreCert :=
  ⟨18, [0, 5, 7, 12, 14, 17, 19, 21, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .symmetric 10 (some (4, 2))), (12, .packing (some (3, 2))), (14, .symmetric 5 (some (2, 2))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (21, .packing (some (3, 1))), (24, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_168_ok : coreOK (setting 359 1000 26) start finish core0_168 = true := by
  apply direct_ok <;> decide +kernel

def core0_169 : CoreCert :=
  ⟨20, [0, 1, 2, 11, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 2))), (13, .packing (some (1, 3))), (14, .symmetric 7 (some (5, 1))), (15, .packing (some (3, 1))), (25, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_169_ok : coreOK (setting 359 1000 26) start finish core0_169 = true := by
  apply direct_ok <;> decide +kernel

def core0_170 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (3, 2))), (15, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_170_ok : coreOK (setting 359 1000 26) start finish core0_170 = true := by
  apply direct_ok <;> decide +kernel

def core0_171 : CoreCert :=
  ⟨24, [0, 2, 7, 9, 14, 16, 19, 21, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (14, .packing (some (4, 2))), (16, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (21, .packing (some (5, 1))), (23, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_171_ok : coreOK (setting 359 1000 26) start finish core0_171 = true := by
  apply direct_ok <;> decide +kernel

def core0_172 : CoreCert :=
  ⟨1, [0, 20, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 (some (3, 2))), (26, .packing (some (4, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_172_ok : coreOK (setting 359 1000 29) start finish core0_172 = true := by
  apply direct_ok <;> decide +kernel

def core0_173 : CoreCert :=
  ⟨4, [0, 1, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .packing (some (3, 2))), (26, .packing (some (3, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_173_ok : coreOK (setting 359 1000 29) start finish core0_173 = true := by
  apply direct_ok <;> decide +kernel

def core0_174 : CoreCert :=
  ⟨7, [0, 1, 2, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (3, 2))), (2, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_174_ok : coreOK (setting 359 1000 29) start finish core0_174 = true := by
  apply direct_ok <;> decide +kernel

def core0_175 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_175_ok : coreOK (setting 359 1000 29) start finish core0_175 = true := by
  apply direct_ok <;> decide +kernel

def core0_176 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_176_ok : coreOK (setting 359 1000 29) start finish core0_176 = true := by
  apply direct_ok <;> decide +kernel

def core0_177 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (25, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_177_ok : coreOK (setting 359 1000 29) start finish core0_177 = true := by
  apply direct_ok <;> decide +kernel

def core0_178 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .symmetric 5 (some (2, 2))), (28, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core0_178_ok : coreOK (setting 359 1000 29) start finish core0_178 = true := by
  apply direct_ok <;> decide +kernel

def core0_179 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_179_ok : coreOK (setting 359 1000 29) start finish core0_179 = true := by
  apply direct_ok <;> decide +kernel

def core0_180 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (3, 2))), (5, .symmetric 5 (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_180_ok : coreOK (setting 359 1000 29) start finish core0_180 = true := by
  apply direct_ok <;> decide +kernel

def core0_181 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (4, 2))), (4, .symmetric 7 (some (3, 2))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_181_ok : coreOK (setting 359 1000 29) start finish core0_181 = true := by
  apply direct_ok <;> decide +kernel

def core0_182 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11, 16, 17, 21, 22, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (4, 2))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (2, 2))), (27, .packing (some (4, 2))), (28, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_182_ok : coreOK (setting 359 1000 32) start finish core0_182 = true := by
  apply direct_ok <;> decide +kernel

def core0_183 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 10, 14, 15, 19, 23, 24, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (4, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (15, .packing (some (3, 1))), (19, .packing (some (2, 2))), (23, .packing (some (1, 3))), (24, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_183_ok : coreOK (setting 359 1000 32) start finish core0_183 = true := by
  apply direct_ok <;> decide +kernel

def core0_184 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 16, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_184_ok : coreOK (setting 359 1000 32) start finish core0_184 = true := by
  apply direct_ok <;> decide +kernel

def core0_185 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 17, 21, 24, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_185_ok : coreOK (setting 359 1000 32) start finish core0_185 = true := by
  apply direct_ok <;> decide +kernel

def core0_186 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16, 17, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_186_ok : coreOK (setting 359 1000 32) start finish core0_186 = true := by
  apply direct_ok <;> decide +kernel

def core0_187 : CoreCert :=
  ⟨4, [0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (2, 2))), (28, .symmetric 7 (some (3, 2))), (29, .packing (some (4, 2))), (30, .packing (some (1, 3))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_187_ok : coreOK (setting 359 1000 32) start finish core0_187 = true := by
  apply direct_ok <;> decide +kernel

def core0_188 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13, 16, 19, 22, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 2))), (6, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (4, 2))), (22, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_188_ok : coreOK (setting 359 1000 32) start finish core0_188 = true := by
  apply direct_ok <;> decide +kernel

def core0_189 : CoreCert :=
  ⟨4, [0, 3, 7, 10, 14, 17, 21, 24, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (1, 3))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (4, 2))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_189_ok : coreOK (setting 359 1000 32) start finish core0_189 = true := by
  apply direct_ok <;> decide +kernel

def core0_190 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 16, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_190_ok : coreOK (setting 359 1000 32) start finish core0_190 = true := by
  apply direct_ok <;> decide +kernel

def core0_191 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 19, 23, 24, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_191_ok : coreOK (setting 359 1000 32) start finish core0_191 = true := by
  apply direct_ok <;> decide +kernel

def core0_192 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14, 16, 21, 23, 25, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (16, .packing (some (1, 3))), (21, .packing (some (3, 1))), (23, .packing (some (1, 3))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_192_ok : coreOK (setting 359 1000 32) start finish core0_192 = true := by
  apply direct_ok <;> decide +kernel

def core0_193 : CoreCert :=
  ⟨4, [0, 7, 9, 11, 13, 15, 17, 24, 26, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .packing (some (4, 2))), (15, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (26, .packing (some (2, 2))), (28, .symmetric 7 (some (3, 2))), (30, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_193_ok : coreOK (setting 359 1000 32) start finish core0_193 = true := by
  apply direct_ok <;> decide +kernel

def core0_194 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 17, 18, 19, 20, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (17, .packing (some (1, 3))), (18, .packing (some (3, 2))), (19, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_194_ok : coreOK (setting 359 1000 32) start finish core0_194 = true := by
  apply direct_ok <;> decide +kernel

def core0_195 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_195_ok : coreOK (setting 359 1000 32) start finish core0_195 = true := by
  apply direct_ok <;> decide +kernel

def core0_196 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_196_ok : coreOK (setting 359 1000 32) start finish core0_196 = true := by
  apply direct_ok <;> decide +kernel

def core0_197 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_197_ok : coreOK (setting 359 1000 32) start finish core0_197 = true := by
  apply direct_ok <;> decide +kernel

def core0_198 : CoreCert :=
  ⟨16, [0, 1, 4, 7, 10, 13, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (10, .packing (some (3, 2))), (13, .packing (some (1, 3))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_198_ok : coreOK (setting 359 1000 32) start finish core0_198 = true := by
  apply direct_ok <;> decide +kernel

def core0_199 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_199_ok : coreOK (setting 359 1000 32) start finish core0_199 = true := by
  apply direct_ok <;> decide +kernel

def core0_200 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_200_ok : coreOK (setting 359 1000 32) start finish core0_200 = true := by
  apply direct_ok <;> decide +kernel

def core0_201 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 11, 12, 17, 22, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (6, .packing (some (3, 2))), (7, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (27, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_201_ok : coreOK (setting 359 1000 32) start finish core0_201 = true := by
  apply direct_ok <;> decide +kernel

def core0_202 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 12, 13, 19, 20, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_202_ok : coreOK (setting 359 1000 32) start finish core0_202 = true := by
  apply direct_ok <;> decide +kernel

def core0_203 : CoreCert :=
  ⟨16, [0, 1, 9, 10, 11, 12, 20, 21, 22, 23, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_203_ok : coreOK (setting 359 1000 32) start finish core0_203 = true := by
  apply direct_ok <;> decide +kernel

def core0_204 : CoreCert :=
  ⟨16, [0, 2, 4, 9, 11, 13, 18, 20, 25, 27, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (1, 3))), (27, .packing (some (2, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_204_ok : coreOK (setting 359 1000 32) start finish core0_204 = true := by
  apply direct_ok <;> decide +kernel

def core0_205 : CoreCert :=
  ⟨16, [0, 2, 4, 11, 13, 15, 17, 19, 21, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (1, 3))), (17, .packing (some (1, 3))), (19, .packing (some (2, 2))), (21, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_205_ok : coreOK (setting 359 1000 32) start finish core0_205 = true := by
  apply direct_ok <;> decide +kernel

def core0_206 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 14, 18, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (11, .packing (some (2, 2))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (21, .packing (some (2, 2))), (25, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_206_ok : coreOK (setting 359 1000 32) start finish core0_206 = true := by
  apply direct_ok <;> decide +kernel

def core0_207 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_207_ok : coreOK (setting 359 1000 32) start finish core0_207 = true := by
  apply direct_ok <;> decide +kernel

def core0_208 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_208_ok : coreOK (setting 359 1000 32) start finish core0_208 = true := by
  apply direct_ok <;> decide +kernel

def core0_209 : CoreCert :=
  ⟨16, [0, 3, 5, 7, 12, 14, 19, 21, 23, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_209_ok : coreOK (setting 359 1000 32) start finish core0_209 = true := by
  apply direct_ok <;> decide +kernel

def core0_210 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_210_ok : coreOK (setting 359 1000 32) start finish core0_210 = true := by
  apply direct_ok <;> decide +kernel

def core0_211 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 19, 22, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (1, 3))), (22, .packing (some (3, 2))), (25, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_211_ok : coreOK (setting 359 1000 32) start finish core0_211 = true := by
  apply direct_ok <;> decide +kernel

def core0_212 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_212_ok : coreOK (setting 359 1000 32) start finish core0_212 = true := by
  apply direct_ok <;> decide +kernel

def core0_213 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_213_ok : coreOK (setting 359 1000 32) start finish core0_213 = true := by
  apply direct_ok <;> decide +kernel

def core0_214 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 10, 15, 20, 21, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (15, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (25, .packing (some (3, 1))), (26, .packing (some (3, 2))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_214_ok : coreOK (setting 359 1000 32) start finish core0_214 = true := by
  apply direct_ok <;> decide +kernel

def core0_215 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 13, 14, 18, 19, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (9, .packing (some (1, 3))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (19, .packing (some (3, 1))), (23, .packing (some (1, 3))), (27, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_215_ok : coreOK (setting 359 1000 32) start finish core0_215 = true := by
  apply direct_ok <;> decide +kernel

def core0_216 : CoreCert :=
  ⟨16, [0, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (1, 3))), (7, .packing (some (3, 1))), (10, .packing (some (3, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2))), (17, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_216_ok : coreOK (setting 359 1000 32) start finish core0_216 = true := by
  apply direct_ok <;> decide +kernel

def core0_217 : CoreCert :=
  ⟨16, [0, 11, 12, 13, 14, 15, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (2, 2))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_217_ok : coreOK (setting 359 1000 32) start finish core0_217 = true := by
  apply direct_ok <;> decide +kernel

def core0_218 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 34, 35], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_218_ok : coreOK (setting 359 1000 36) start finish core0_218 = true := by
  apply direct_ok <;> decide +kernel

def core0_219 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 13, 18, 21, 23, 26, 31, 34], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 2))), (8, .packing (some (2, 2))), (10, .packing (some (3, 1))), (13, .packing (some (1, 3))), (18, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 2))), (26, .packing (some (2, 2))), (31, .packing (some (1, 3))), (34, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_219_ok : coreOK (setting 359 1000 36) start finish core0_219 = true := by
  apply direct_ok <;> decide +kernel

def core0_220 : CoreCert :=
  ⟨12, [0, 3, 7, 10, 11, 14, 18, 21, 22, 25, 29, 32], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (10, .packing (some (3, 1))), (11, .packing (some (3, 2))), (14, .packing (some (2, 2))), (18, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))), (25, .packing (some (1, 3))), (29, .packing (some (3, 2))), (32, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_220_ok : coreOK (setting 359 1000 36) start finish core0_220 = true := by
  apply direct_ok <;> decide +kernel

def core0_221 : CoreCert :=
  ⟨2, [0, 5, 7, 9, 14, 16, 18, 23, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (5, 1))), (9, .packing (some (1, 3))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (23, .packing (some (3, 1))), (25, .packing (some (2, 2))), (27, .packing (some (1, 3))), (29, .symmetric 4 (some (3, 1))), (34, .packing (some (3, 1))), (36, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_221_ok : coreOK (setting 359 1000 38) start finish core0_221 = true := by
  apply direct_ok <;> decide +kernel

def core0_222 : CoreCert :=
  ⟨4, [0, 1, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_222_ok : coreOK (setting 359 1000 38) start finish core0_222 = true := by
  apply direct_ok <;> decide +kernel

def core0_223 : CoreCert :=
  ⟨6, [0, 1, 15, 16, 17, 18, 19, 20, 21, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (15, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))), (21, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_223_ok : coreOK (setting 359 1000 38) start finish core0_223 = true := by
  apply direct_ok <;> decide +kernel

def core0_224 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 11, 16, 18, 20, 25, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (16, .packing (some (3, 1))), (18, .packing (some (1, 3))), (20, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (5, 1))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_224_ok : coreOK (setting 359 1000 38) start finish core0_224 = true := by
  apply direct_ok <;> decide +kernel

def core0_225 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (2, 2))), (22, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_225_ok : coreOK (setting 359 1000 38) start finish core0_225 = true := by
  apply direct_ok <;> decide +kernel

def core0_226 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .symmetric 7 (some (5, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (2, 2))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_226_ok : coreOK (setting 359 1000 38) start finish core0_226 = true := by
  apply direct_ok <;> decide +kernel

def core0_227 : CoreCert :=
  ⟨14, [0, 2, 4, 9, 11, 13, 18, 20, 22, 27, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (1, 3))), (13, .symmetric 4 (some (3, 1))), (18, .packing (some (2, 2))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (27, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (2, 2))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_227_ok : coreOK (setting 359 1000 38) start finish core0_227 = true := by
  apply direct_ok <;> decide +kernel

def core0_228 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))), (22, .packing (some (2, 2))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (37, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_228_ok : coreOK (setting 359 1000 38) start finish core0_228 = true := by
  apply direct_ok <;> decide +kernel

def core0_229 : CoreCert :=
  ⟨18, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (1, 3))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_229_ok : coreOK (setting 359 1000 38) start finish core0_229 = true := by
  apply direct_ok <;> decide +kernel

def core0_230 : CoreCert :=
  ⟨20, [0, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (1, 3))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_230_ok : coreOK (setting 359 1000 38) start finish core0_230 = true := by
  apply direct_ok <;> decide +kernel

def core0_231 : CoreCert :=
  ⟨22, [0, 1, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_231_ok : coreOK (setting 359 1000 38) start finish core0_231 = true := by
  apply direct_ok <;> decide +kernel

def core0_232 : CoreCert :=
  ⟨24, [0, 5, 7, 9, 11, 16, 18, 20, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (20, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (27, .packing (some (1, 3))), (29, .packing (some (1, 3))), (34, .packing (some (3, 1))), (36, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_232_ok : coreOK (setting 359 1000 38) start finish core0_232 = true := by
  apply direct_ok <;> decide +kernel

def core0_233 : CoreCert :=
  ⟨26, [0, 1, 2, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 7 (some (5, 1))), (21, .packing (some (3, 1))), (35, .symmetric 4 (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_233_ok : coreOK (setting 359 1000 38) start finish core0_233 = true := by
  apply direct_ok <;> decide +kernel

def core0_234 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (3, 2))), (21, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_234_ok : coreOK (setting 359 1000 38) start finish core0_234 = true := by
  apply direct_ok <;> decide +kernel

def core0_235 : CoreCert :=
  ⟨30, [0, 2, 7, 9, 11, 13, 18, 20, 22, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (5, 1))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .packing (some (1, 3))), (22, .packing (some (3, 1))), (27, .packing (some (2, 2))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_235_ok : coreOK (setting 359 1000 38) start finish core0_235 = true := by
  apply direct_ok <;> decide +kernel

def core0_236 : CoreCert :=
  ⟨32, [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (2, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (5, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (37, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_236_ok : coreOK (setting 359 1000 38) start finish core0_236 = true := by
  apply direct_ok <;> decide +kernel

def core0_237 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (3, 1))), (18, .symmetric 4 (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (5, 1))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_237_ok : coreOK (setting 359 1000 38) start finish core0_237 = true := by
  apply direct_ok <;> decide +kernel

def core0_238 : CoreCert :=
  ⟨36, [0, 2, 4, 9, 11, 13, 15, 20, 22, 24, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (1, 3))), (13, .packing (some (2, 2))), (15, .packing (some (3, 1))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (24, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (5, 1))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_238_ok : coreOK (setting 359 1000 38) start finish core0_238 = true := by
  apply direct_ok <;> decide +kernel

def core0_239 : CoreCert :=
  ⟨1, [0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .symmetric 4 (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_239_ok : coreOK (setting 359 1000 41) start finish core0_239 = true := by
  apply direct_ok <;> decide +kernel

def core0_240 : CoreCert :=
  ⟨4, [0, 1, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_240_ok : coreOK (setting 359 1000 41) start finish core0_240 = true := by
  apply direct_ok <;> decide +kernel

def core0_241 : CoreCert :=
  ⟨7, [0, 1, 2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_241_ok : coreOK (setting 359 1000 41) start finish core0_241 = true := by
  apply direct_ok <;> decide +kernel

def core0_242 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_242_ok : coreOK (setting 359 1000 41) start finish core0_242 = true := by
  apply direct_ok <;> decide +kernel

def core0_243 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (2, 2))), (37, .symmetric 7 (some (5, 1))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_243_ok : coreOK (setting 359 1000 41) start finish core0_243 = true := by
  apply direct_ok <;> decide +kernel

def core0_244 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (5, 1))), (38, .packing (some (3, 2))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_244_ok : coreOK (setting 359 1000 41) start finish core0_244 = true := by
  apply direct_ok <;> decide +kernel

def core0_245 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_245_ok : coreOK (setting 359 1000 41) start finish core0_245 = true := by
  apply direct_ok <;> decide +kernel

def core0_246 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_246_ok : coreOK (setting 359 1000 41) start finish core0_246 = true := by
  apply direct_ok <;> decide +kernel

def core0_247 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (3, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_247_ok : coreOK (setting 359 1000 41) start finish core0_247 = true := by
  apply direct_ok <;> decide +kernel

def core0_248 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (5, 1))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_248_ok : coreOK (setting 359 1000 41) start finish core0_248 = true := by
  apply direct_ok <;> decide +kernel

def core0_249 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_249_ok : coreOK (setting 359 1000 41) start finish core0_249 = true := by
  apply direct_ok <;> decide +kernel

def core0_250 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core0_250_ok : coreOK (setting 359 1000 41) start finish core0_250 = true := by
  apply direct_ok <;> decide +kernel

def core0_251 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (5, 1))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_251_ok : coreOK (setting 359 1000 41) start finish core0_251 = true := by
  apply direct_ok <;> decide +kernel

def core0_252 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_252_ok : coreOK (setting 359 1000 41) start finish core0_252 = true := by
  apply direct_ok <;> decide +kernel

def core0_253 : CoreCert :=
  ⟨1, [0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (3, 2))), (41, .packing (some (3, 2))), (42, .packing (some (1, 3))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_253_ok : coreOK (setting 359 1000 47) start finish core0_253 = true := by
  apply direct_ok <;> decide +kernel

def core0_254 : CoreCert :=
  ⟨4, [0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (3, 2))), (41, .packing (some (3, 2))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_254_ok : coreOK (setting 359 1000 47) start finish core0_254 = true := by
  apply direct_ok <;> decide +kernel

def core0_255 : CoreCert :=
  ⟨7, [0, 1, 2, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (3, 2))), (2, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (3, 2))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_255_ok : coreOK (setting 359 1000 47) start finish core0_255 = true := by
  apply direct_ok <;> decide +kernel

def core0_256 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (3, 2))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_256_ok : coreOK (setting 359 1000 47) start finish core0_256 = true := by
  apply direct_ok <;> decide +kernel

def core0_257 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (2, 2))), (41, .packing (some (2, 2))), (42, .packing (some (3, 2))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_257_ok : coreOK (setting 359 1000 47) start finish core0_257 = true := by
  apply direct_ok <;> decide +kernel

def core0_258 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (3, 2))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_258_ok : coreOK (setting 359 1000 47) start finish core0_258 = true := by
  apply direct_ok <;> decide +kernel

def core0_259 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (2, 2))), (43, .symmetric 7 (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_259_ok : coreOK (setting 359 1000 47) start finish core0_259 = true := by
  apply direct_ok <;> decide +kernel

def core0_260 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (2, 2))), (43, .packing (some (3, 2))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_260_ok : coreOK (setting 359 1000 47) start finish core0_260 = true := by
  apply direct_ok <;> decide +kernel

def core0_261 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (3, 2))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_261_ok : coreOK (setting 359 1000 47) start finish core0_261 = true := by
  apply direct_ok <;> decide +kernel

def core0_262 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (3, 2))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_262_ok : coreOK (setting 359 1000 47) start finish core0_262 = true := by
  apply direct_ok <;> decide +kernel

def core0_263 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .symmetric 4 (some (3, 1))), (44, .packing (some (2, 2))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_263_ok : coreOK (setting 359 1000 47) start finish core0_263 = true := by
  apply direct_ok <;> decide +kernel

def core0_264 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (43, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_264_ok : coreOK (setting 359 1000 47) start finish core0_264 = true := by
  apply direct_ok <;> decide +kernel

def core0_265 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (2, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_265_ok : coreOK (setting 359 1000 47) start finish core0_265 = true := by
  apply direct_ok <;> decide +kernel

def core0_266 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (45, .packing (some (3, 1))), (46, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_266_ok : coreOK (setting 359 1000 47) start finish core0_266 = true := by
  apply direct_ok <;> decide +kernel

def core0_267 : CoreCert :=
  ⟨43, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (3, 2))), (7, .packing (some (3, 2))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (46, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_267_ok : coreOK (setting 359 1000 47) start finish core0_267 = true := by
  apply direct_ok <;> decide +kernel

def core0_268 : CoreCert :=
  ⟨46, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (1, 3))), (6, .packing (some (3, 2))), (7, .packing (some (3, 2))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_268_ok : coreOK (setting 359 1000 47) start finish core0_268 = true := by
  apply direct_ok <;> decide +kernel

def core0_269 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 11, 12, 13, 21, 22, 23, 31, 32, 33, 40, 41, 42, 43], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .packing (some (2, 2))), (13, .packing (some (3, 1))), (21, .packing (some (1, 3))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (31, .packing (some (1, 3))), (32, .packing (some (2, 2))), (33, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (1, 3))), (42, .packing (some (2, 2))), (43, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_269_ok : coreOK (setting 359 1000 50) start finish core0_269 = true := by
  apply direct_ok <;> decide +kernel

def core0_270 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 21, 22, 23, 24, 25, 26, 27, 28, 45, 46, 47, 48, 49], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (2, 2))), (23, .packing (some (3, 2))), (24, .packing (some (1, 3))), (25, .packing (some (1, 3))), (26, .packing (some (1, 3))), (27, .packing (some (2, 2))), (28, .packing (some (3, 1))), (45, .packing (some (3, 1))), (46, .packing (some (3, 1))), (47, .packing (some (2, 2))), (48, .packing (some (3, 2))), (49, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_270_ok : coreOK (setting 359 1000 50) start finish core0_270 = true := by
  apply direct_ok <;> decide +kernel

def core0_271 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (2, 2))), (43, .packing (some (2, 2))), (44, .packing (some (3, 2))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3))), (47, .packing (some (1, 3))), (48, .packing (some (1, 3))), (49, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_271_ok : coreOK (setting 359 1000 50) start finish core0_271 = true := by
  apply direct_ok <;> decide +kernel

def core0_272 : CoreCert :=
  ⟨10, [0, 1, 4, 7, 11, 14, 17, 21, 24, 27, 31, 34, 37, 40, 41, 44, 47], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .packing (some (2, 2))), (7, .packing (some (1, 3))), (11, .packing (some (3, 1))), (14, .packing (some (2, 2))), (17, .packing (some (1, 3))), (21, .packing (some (3, 1))), (24, .packing (some (2, 2))), (27, .packing (some (1, 3))), (31, .packing (some (3, 1))), (34, .packing (some (2, 2))), (37, .packing (some (1, 3))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (3, 1))), (44, .packing (some (2, 2))), (47, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_272_ok : coreOK (setting 359 1000 50) start finish core0_272 = true := by
  apply direct_ok <;> decide +kernel

def core0_273 : CoreCert :=
  ⟨10, [0, 1, 6, 7, 11, 12, 17, 18, 22, 23, 28, 29, 33, 34, 39, 40, 45], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (6, .packing (some (1, 3))), (7, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .packing (some (2, 2))), (17, .packing (some (1, 3))), (18, .packing (some (3, 1))), (22, .packing (some (2, 2))), (23, .packing (some (2, 2))), (28, .packing (some (1, 3))), (29, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 2))), (39, .packing (some (1, 3))), (40, .symmetric 4 (some (3, 1))), (45, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core0_273_ok : coreOK (setting 359 1000 50) start finish core0_273 = true := by
  apply direct_ok <;> decide +kernel

def core0_274 : CoreCert :=
  ⟨10, [0, 1, 6, 7, 12, 13, 18, 19, 25, 26, 31, 32, 37, 38, 43, 44, 45], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (6, .packing (some (1, 3))), (7, .packing (some (2, 2))), (12, .packing (some (2, 2))), (13, .packing (some (3, 2))), (18, .packing (some (3, 1))), (19, .packing (some (1, 3))), (25, .packing (some (1, 3))), (26, .packing (some (3, 1))), (31, .packing (some (1, 3))), (32, .packing (some (2, 2))), (37, .packing (some (2, 2))), (38, .packing (some (3, 2))), (43, .packing (some (3, 1))), (44, .packing (some (1, 3))), (45, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_274_ok : coreOK (setting 359 1000 50) start finish core0_274 = true := by
  apply direct_ok <;> decide +kernel

def core0_275 : CoreCert :=
  ⟨10, [0, 2, 7, 9, 11, 16, 18, 23, 25, 27, 32, 34, 36, 41, 43, 45, 48], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (1, 3))), (18, .packing (some (3, 2))), (23, .packing (some (3, 1))), (25, .packing (some (1, 3))), (27, .packing (some (2, 2))), (32, .packing (some (2, 2))), (34, .packing (some (1, 3))), (36, .packing (some (3, 1))), (41, .packing (some (1, 3))), (43, .packing (some (3, 2))), (45, .packing (some (3, 1))), (48, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_275_ok : coreOK (setting 359 1000 50) start finish core0_275 = true := by
  apply direct_ok <;> decide +kernel

def core0_276 : CoreCert :=
  ⟨10, [0, 2, 7, 9, 12, 14, 19, 21, 26, 28, 31, 33, 38, 40, 43, 45, 47], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (12, .packing (some (2, 2))), (14, .packing (some (3, 2))), (19, .packing (some (1, 3))), (21, .packing (some (3, 1))), (26, .packing (some (1, 3))), (28, .packing (some (3, 1))), (31, .packing (some (1, 3))), (33, .packing (some (2, 2))), (38, .packing (some (1, 3))), (40, .symmetric 4 (some (3, 1))), (43, .packing (some (3, 1))), (45, .packing (some (3, 2))), (47, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_276_ok : coreOK (setting 359 1000 50) start finish core0_276 = true := by
  apply direct_ok <;> decide +kernel

def core0_277 : CoreCert :=
  ⟨10, [0, 3, 6, 8, 11, 14, 17, 22, 25, 28, 31, 33, 36, 39, 42, 45, 47], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 2))), (6, .packing (some (3, 1))), (8, .packing (some (3, 1))), (11, .packing (some (1, 3))), (14, .packing (some (1, 3))), (17, .packing (some (2, 2))), (22, .packing (some (2, 2))), (25, .packing (some (1, 3))), (28, .packing (some (3, 2))), (31, .packing (some (3, 1))), (33, .packing (some (3, 1))), (36, .packing (some (1, 3))), (39, .packing (some (1, 3))), (42, .packing (some (2, 2))), (45, .packing (some (3, 1))), (47, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core0_277_ok : coreOK (setting 359 1000 50) start finish core0_277 = true := by
  apply direct_ok <;> decide +kernel

def core0_278 : CoreCert :=
  ⟨10, [0, 3, 6, 9, 13, 16, 19, 23, 26, 29, 33, 36, 39, 40, 43, 46, 49], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (1, 3))), (16, .packing (some (2, 2))), (19, .packing (some (3, 1))), (23, .packing (some (1, 3))), (26, .packing (some (2, 2))), (29, .packing (some (3, 1))), (33, .packing (some (1, 3))), (36, .packing (some (2, 2))), (39, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (43, .packing (some (1, 3))), (46, .packing (some (2, 2))), (49, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_278_ok : coreOK (setting 359 1000 50) start finish core0_278 = true := by
  apply direct_ok <;> decide +kernel

def core0_279 : CoreCert :=
  ⟨10, [0, 3, 8, 11, 13, 16, 19, 21, 24, 27, 29, 32, 37, 40, 42, 45, 48], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (8, .packing (some (1, 3))), (11, .packing (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (3, 1))), (21, .packing (some (1, 3))), (24, .packing (some (3, 2))), (27, .packing (some (3, 1))), (29, .packing (some (1, 3))), (32, .packing (some (2, 2))), (37, .packing (some (1, 3))), (40, .symmetric 4 (some (3, 1))), (42, .packing (some (2, 2))), (45, .packing (some (3, 2))), (48, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_279_ok : coreOK (setting 359 1000 50) start finish core0_279 = true := by
  apply direct_ok <;> decide +kernel

def core0_280 : CoreCert :=
  ⟨10, [0, 4, 8, 9, 13, 17, 18, 22, 23, 27, 31, 32, 36, 40, 41, 45, 49], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (3, 2))), (8, .packing (some (3, 1))), (9, .packing (some (1, 3))), (13, .packing (some (2, 2))), (17, .packing (some (3, 1))), (18, .packing (some (1, 3))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (27, .packing (some (1, 3))), (31, .packing (some (3, 1))), (32, .packing (some (2, 2))), (36, .packing (some (1, 3))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (1, 3))), (45, .packing (some (3, 2))), (49, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core0_280_ok : coreOK (setting 359 1000 50) start finish core0_280 = true := by
  apply direct_ok <;> decide +kernel

def core0_281 : CoreCert :=
  ⟨10, [0, 4, 8, 12, 13, 16, 17, 21, 25, 29, 33, 37, 38, 41, 42, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (8, .packing (some (3, 2))), (12, .packing (some (2, 2))), (13, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (2, 2))), (21, .packing (some (1, 3))), (25, .packing (some (1, 3))), (29, .packing (some (1, 3))), (33, .packing (some (3, 2))), (37, .packing (some (2, 2))), (38, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (2, 2))), (45, .packing (some (3, 1))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_281_ok : coreOK (setting 359 1000 50) start finish core0_281 = true := by
  apply direct_ok <;> decide +kernel

def core0_282 : CoreCert :=
  ⟨10, [0, 7, 8, 9, 17, 18, 19, 27, 28, 29, 37, 38, 39, 40, 47, 48, 49], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (2, 2))), (9, .packing (some (1, 3))), (17, .packing (some (3, 1))), (18, .packing (some (2, 2))), (19, .packing (some (1, 3))), (27, .packing (some (3, 1))), (28, .packing (some (2, 2))), (29, .packing (some (1, 3))), (37, .packing (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (1, 3))), (40, .symmetric 4 (some (3, 1))), (47, .packing (some (3, 1))), (48, .packing (some (2, 2))), (49, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core0_282_ok : coreOK (setting 359 1000 50) start finish core0_282 = true := by
  apply direct_ok <;> decide +kernel

def certs0 : List (ℕ × CoreCert) :=
  [(13, core0_0), (13, core0_1), (13, core0_2), (13, core0_3), (13, core0_4), (13, core0_5), (13, core0_6),
   (13, core0_7), (13, core0_8), (13, core0_9), (13, core0_10), (13, core0_11), (13, core0_12), (13, core0_13),
   (13, core0_14), (16, core0_15), (16, core0_16), (16, core0_17), (16, core0_18), (16, core0_19), (16, core0_20),
   (16, core0_21), (16, core0_22), (16, core0_23), (16, core0_24), (16, core0_25), (16, core0_26), (16, core0_27),
   (16, core0_28), (16, core0_29), (16, core0_30), (16, core0_31), (16, core0_32), (16, core0_33), (16, core0_34),
   (16, core0_35), (16, core0_36), (16, core0_37), (16, core0_38), (16, core0_39), (16, core0_40), (16, core0_41),
   (16, core0_42), (16, core0_43), (16, core0_44), (16, core0_45), (16, core0_46), (16, core0_47), (16, core0_48),
   (16, core0_49), (16, core0_50), (16, core0_51), (16, core0_52), (16, core0_53), (16, core0_54), (16, core0_55),
   (16, core0_56), (16, core0_57), (16, core0_58), (16, core0_59), (16, core0_60), (16, core0_61), (16, core0_62),
   (16, core0_63), (16, core0_64), (16, core0_65), (16, core0_66), (16, core0_67), (16, core0_68), (16, core0_69),
   (16, core0_70), (16, core0_71), (16, core0_72), (16, core0_73), (16, core0_74), (16, core0_75), (16, core0_76),
   (16, core0_77), (16, core0_78), (16, core0_79), (16, core0_80), (16, core0_81), (16, core0_82), (16, core0_83),
   (16, core0_84), (17, core0_85), (17, core0_86), (17, core0_87), (17, core0_88), (17, core0_89), (17, core0_90),
   (18, core0_91), (18, core0_92), (18, core0_93), (19, core0_94), (19, core0_95), (19, core0_96), (19, core0_97),
   (19, core0_98), (19, core0_99), (19, core0_100), (19, core0_101), (19, core0_102), (19, core0_103), (19, core0_104),
   (19, core0_105), (19, core0_106), (19, core0_107), (19, core0_108), (19, core0_109), (19, core0_110), (19, core0_111),
   (19, core0_112), (19, core0_113), (19, core0_114), (19, core0_115), (19, core0_116), (19, core0_117), (23, core0_118),
   (23, core0_119), (23, core0_120), (23, core0_121), (23, core0_122), (23, core0_123), (23, core0_124), (23, core0_125),
   (24, core0_126), (24, core0_127), (24, core0_128), (24, core0_129), (25, core0_130), (25, core0_131), (25, core0_132),
   (25, core0_133), (25, core0_134), (25, core0_135), (25, core0_136), (25, core0_137), (25, core0_138), (25, core0_139),
   (25, core0_140), (25, core0_141), (25, core0_142), (25, core0_143), (25, core0_144), (25, core0_145), (25, core0_146),
   (25, core0_147), (25, core0_148), (25, core0_149), (25, core0_150), (25, core0_151), (25, core0_152), (25, core0_153),
   (25, core0_154), (25, core0_155), (25, core0_156), (25, core0_157), (25, core0_158), (25, core0_159), (26, core0_160),
   (26, core0_161), (26, core0_162), (26, core0_163), (26, core0_164), (26, core0_165), (26, core0_166), (26, core0_167),
   (26, core0_168), (26, core0_169), (26, core0_170), (26, core0_171), (29, core0_172), (29, core0_173), (29, core0_174),
   (29, core0_175), (29, core0_176), (29, core0_177), (29, core0_178), (29, core0_179), (29, core0_180), (29, core0_181),
   (32, core0_182), (32, core0_183), (32, core0_184), (32, core0_185), (32, core0_186), (32, core0_187), (32, core0_188),
   (32, core0_189), (32, core0_190), (32, core0_191), (32, core0_192), (32, core0_193), (32, core0_194), (32, core0_195),
   (32, core0_196), (32, core0_197), (32, core0_198), (32, core0_199), (32, core0_200), (32, core0_201), (32, core0_202),
   (32, core0_203), (32, core0_204), (32, core0_205), (32, core0_206), (32, core0_207), (32, core0_208), (32, core0_209),
   (32, core0_210), (32, core0_211), (32, core0_212), (32, core0_213), (32, core0_214), (32, core0_215), (32, core0_216),
   (32, core0_217), (36, core0_218), (36, core0_219), (36, core0_220), (38, core0_221), (38, core0_222), (38, core0_223),
   (38, core0_224), (38, core0_225), (38, core0_226), (38, core0_227), (38, core0_228), (38, core0_229), (38, core0_230),
   (38, core0_231), (38, core0_232), (38, core0_233), (38, core0_234), (38, core0_235), (38, core0_236), (38, core0_237),
   (38, core0_238), (41, core0_239), (41, core0_240), (41, core0_241), (41, core0_242), (41, core0_243), (41, core0_244),
   (41, core0_245), (41, core0_246), (41, core0_247), (41, core0_248), (41, core0_249), (41, core0_250), (41, core0_251),
   (41, core0_252), (47, core0_253), (47, core0_254), (47, core0_255), (47, core0_256), (47, core0_257), (47, core0_258),
   (47, core0_259), (47, core0_260), (47, core0_261), (47, core0_262), (47, core0_263), (47, core0_264), (47, core0_265),
   (47, core0_266), (47, core0_267), (47, core0_268), (50, core0_269), (50, core0_270), (50, core0_271), (50, core0_272),
   (50, core0_273), (50, core0_274), (50, core0_275), (50, core0_276), (50, core0_277), (50, core0_278), (50, core0_279),
   (50, core0_280), (50, core0_281), (50, core0_282)]

theorem certs0_ok : certs0.all (fun r => coreOK (setting 359 1000 r.1) start finish r.2) = true := by
  unfold certs0
  refine all_cons_ok core0_0_ok ?_
  refine all_cons_ok core0_1_ok ?_
  refine all_cons_ok core0_2_ok ?_
  refine all_cons_ok core0_3_ok ?_
  refine all_cons_ok core0_4_ok ?_
  refine all_cons_ok core0_5_ok ?_
  refine all_cons_ok core0_6_ok ?_
  refine all_cons_ok core0_7_ok ?_
  refine all_cons_ok core0_8_ok ?_
  refine all_cons_ok core0_9_ok ?_
  refine all_cons_ok core0_10_ok ?_
  refine all_cons_ok core0_11_ok ?_
  refine all_cons_ok core0_12_ok ?_
  refine all_cons_ok core0_13_ok ?_
  refine all_cons_ok core0_14_ok ?_
  refine all_cons_ok core0_15_ok ?_
  refine all_cons_ok core0_16_ok ?_
  refine all_cons_ok core0_17_ok ?_
  refine all_cons_ok core0_18_ok ?_
  refine all_cons_ok core0_19_ok ?_
  refine all_cons_ok core0_20_ok ?_
  refine all_cons_ok core0_21_ok ?_
  refine all_cons_ok core0_22_ok ?_
  refine all_cons_ok core0_23_ok ?_
  refine all_cons_ok core0_24_ok ?_
  refine all_cons_ok core0_25_ok ?_
  refine all_cons_ok core0_26_ok ?_
  refine all_cons_ok core0_27_ok ?_
  refine all_cons_ok core0_28_ok ?_
  refine all_cons_ok core0_29_ok ?_
  refine all_cons_ok core0_30_ok ?_
  refine all_cons_ok core0_31_ok ?_
  refine all_cons_ok core0_32_ok ?_
  refine all_cons_ok core0_33_ok ?_
  refine all_cons_ok core0_34_ok ?_
  refine all_cons_ok core0_35_ok ?_
  refine all_cons_ok core0_36_ok ?_
  refine all_cons_ok core0_37_ok ?_
  refine all_cons_ok core0_38_ok ?_
  refine all_cons_ok core0_39_ok ?_
  refine all_cons_ok core0_40_ok ?_
  refine all_cons_ok core0_41_ok ?_
  refine all_cons_ok core0_42_ok ?_
  refine all_cons_ok core0_43_ok ?_
  refine all_cons_ok core0_44_ok ?_
  refine all_cons_ok core0_45_ok ?_
  refine all_cons_ok core0_46_ok ?_
  refine all_cons_ok core0_47_ok ?_
  refine all_cons_ok core0_48_ok ?_
  refine all_cons_ok core0_49_ok ?_
  refine all_cons_ok core0_50_ok ?_
  refine all_cons_ok core0_51_ok ?_
  refine all_cons_ok core0_52_ok ?_
  refine all_cons_ok core0_53_ok ?_
  refine all_cons_ok core0_54_ok ?_
  refine all_cons_ok core0_55_ok ?_
  refine all_cons_ok core0_56_ok ?_
  refine all_cons_ok core0_57_ok ?_
  refine all_cons_ok core0_58_ok ?_
  refine all_cons_ok core0_59_ok ?_
  refine all_cons_ok core0_60_ok ?_
  refine all_cons_ok core0_61_ok ?_
  refine all_cons_ok core0_62_ok ?_
  refine all_cons_ok core0_63_ok ?_
  refine all_cons_ok core0_64_ok ?_
  refine all_cons_ok core0_65_ok ?_
  refine all_cons_ok core0_66_ok ?_
  refine all_cons_ok core0_67_ok ?_
  refine all_cons_ok core0_68_ok ?_
  refine all_cons_ok core0_69_ok ?_
  refine all_cons_ok core0_70_ok ?_
  refine all_cons_ok core0_71_ok ?_
  refine all_cons_ok core0_72_ok ?_
  refine all_cons_ok core0_73_ok ?_
  refine all_cons_ok core0_74_ok ?_
  refine all_cons_ok core0_75_ok ?_
  refine all_cons_ok core0_76_ok ?_
  refine all_cons_ok core0_77_ok ?_
  refine all_cons_ok core0_78_ok ?_
  refine all_cons_ok core0_79_ok ?_
  refine all_cons_ok core0_80_ok ?_
  refine all_cons_ok core0_81_ok ?_
  refine all_cons_ok core0_82_ok ?_
  refine all_cons_ok core0_83_ok ?_
  refine all_cons_ok core0_84_ok ?_
  refine all_cons_ok core0_85_ok ?_
  refine all_cons_ok core0_86_ok ?_
  refine all_cons_ok core0_87_ok ?_
  refine all_cons_ok core0_88_ok ?_
  refine all_cons_ok core0_89_ok ?_
  refine all_cons_ok core0_90_ok ?_
  refine all_cons_ok core0_91_ok ?_
  refine all_cons_ok core0_92_ok ?_
  refine all_cons_ok core0_93_ok ?_
  refine all_cons_ok core0_94_ok ?_
  refine all_cons_ok core0_95_ok ?_
  refine all_cons_ok core0_96_ok ?_
  refine all_cons_ok core0_97_ok ?_
  refine all_cons_ok core0_98_ok ?_
  refine all_cons_ok core0_99_ok ?_
  refine all_cons_ok core0_100_ok ?_
  refine all_cons_ok core0_101_ok ?_
  refine all_cons_ok core0_102_ok ?_
  refine all_cons_ok core0_103_ok ?_
  refine all_cons_ok core0_104_ok ?_
  refine all_cons_ok core0_105_ok ?_
  refine all_cons_ok core0_106_ok ?_
  refine all_cons_ok core0_107_ok ?_
  refine all_cons_ok core0_108_ok ?_
  refine all_cons_ok core0_109_ok ?_
  refine all_cons_ok core0_110_ok ?_
  refine all_cons_ok core0_111_ok ?_
  refine all_cons_ok core0_112_ok ?_
  refine all_cons_ok core0_113_ok ?_
  refine all_cons_ok core0_114_ok ?_
  refine all_cons_ok core0_115_ok ?_
  refine all_cons_ok core0_116_ok ?_
  refine all_cons_ok core0_117_ok ?_
  refine all_cons_ok core0_118_ok ?_
  refine all_cons_ok core0_119_ok ?_
  refine all_cons_ok core0_120_ok ?_
  refine all_cons_ok core0_121_ok ?_
  refine all_cons_ok core0_122_ok ?_
  refine all_cons_ok core0_123_ok ?_
  refine all_cons_ok core0_124_ok ?_
  refine all_cons_ok core0_125_ok ?_
  refine all_cons_ok core0_126_ok ?_
  refine all_cons_ok core0_127_ok ?_
  refine all_cons_ok core0_128_ok ?_
  refine all_cons_ok core0_129_ok ?_
  refine all_cons_ok core0_130_ok ?_
  refine all_cons_ok core0_131_ok ?_
  refine all_cons_ok core0_132_ok ?_
  refine all_cons_ok core0_133_ok ?_
  refine all_cons_ok core0_134_ok ?_
  refine all_cons_ok core0_135_ok ?_
  refine all_cons_ok core0_136_ok ?_
  refine all_cons_ok core0_137_ok ?_
  refine all_cons_ok core0_138_ok ?_
  refine all_cons_ok core0_139_ok ?_
  refine all_cons_ok core0_140_ok ?_
  refine all_cons_ok core0_141_ok ?_
  refine all_cons_ok core0_142_ok ?_
  refine all_cons_ok core0_143_ok ?_
  refine all_cons_ok core0_144_ok ?_
  refine all_cons_ok core0_145_ok ?_
  refine all_cons_ok core0_146_ok ?_
  refine all_cons_ok core0_147_ok ?_
  refine all_cons_ok core0_148_ok ?_
  refine all_cons_ok core0_149_ok ?_
  refine all_cons_ok core0_150_ok ?_
  refine all_cons_ok core0_151_ok ?_
  refine all_cons_ok core0_152_ok ?_
  refine all_cons_ok core0_153_ok ?_
  refine all_cons_ok core0_154_ok ?_
  refine all_cons_ok core0_155_ok ?_
  refine all_cons_ok core0_156_ok ?_
  refine all_cons_ok core0_157_ok ?_
  refine all_cons_ok core0_158_ok ?_
  refine all_cons_ok core0_159_ok ?_
  refine all_cons_ok core0_160_ok ?_
  refine all_cons_ok core0_161_ok ?_
  refine all_cons_ok core0_162_ok ?_
  refine all_cons_ok core0_163_ok ?_
  refine all_cons_ok core0_164_ok ?_
  refine all_cons_ok core0_165_ok ?_
  refine all_cons_ok core0_166_ok ?_
  refine all_cons_ok core0_167_ok ?_
  refine all_cons_ok core0_168_ok ?_
  refine all_cons_ok core0_169_ok ?_
  refine all_cons_ok core0_170_ok ?_
  refine all_cons_ok core0_171_ok ?_
  refine all_cons_ok core0_172_ok ?_
  refine all_cons_ok core0_173_ok ?_
  refine all_cons_ok core0_174_ok ?_
  refine all_cons_ok core0_175_ok ?_
  refine all_cons_ok core0_176_ok ?_
  refine all_cons_ok core0_177_ok ?_
  refine all_cons_ok core0_178_ok ?_
  refine all_cons_ok core0_179_ok ?_
  refine all_cons_ok core0_180_ok ?_
  refine all_cons_ok core0_181_ok ?_
  refine all_cons_ok core0_182_ok ?_
  refine all_cons_ok core0_183_ok ?_
  refine all_cons_ok core0_184_ok ?_
  refine all_cons_ok core0_185_ok ?_
  refine all_cons_ok core0_186_ok ?_
  refine all_cons_ok core0_187_ok ?_
  refine all_cons_ok core0_188_ok ?_
  refine all_cons_ok core0_189_ok ?_
  refine all_cons_ok core0_190_ok ?_
  refine all_cons_ok core0_191_ok ?_
  refine all_cons_ok core0_192_ok ?_
  refine all_cons_ok core0_193_ok ?_
  refine all_cons_ok core0_194_ok ?_
  refine all_cons_ok core0_195_ok ?_
  refine all_cons_ok core0_196_ok ?_
  refine all_cons_ok core0_197_ok ?_
  refine all_cons_ok core0_198_ok ?_
  refine all_cons_ok core0_199_ok ?_
  refine all_cons_ok core0_200_ok ?_
  refine all_cons_ok core0_201_ok ?_
  refine all_cons_ok core0_202_ok ?_
  refine all_cons_ok core0_203_ok ?_
  refine all_cons_ok core0_204_ok ?_
  refine all_cons_ok core0_205_ok ?_
  refine all_cons_ok core0_206_ok ?_
  refine all_cons_ok core0_207_ok ?_
  refine all_cons_ok core0_208_ok ?_
  refine all_cons_ok core0_209_ok ?_
  refine all_cons_ok core0_210_ok ?_
  refine all_cons_ok core0_211_ok ?_
  refine all_cons_ok core0_212_ok ?_
  refine all_cons_ok core0_213_ok ?_
  refine all_cons_ok core0_214_ok ?_
  refine all_cons_ok core0_215_ok ?_
  refine all_cons_ok core0_216_ok ?_
  refine all_cons_ok core0_217_ok ?_
  refine all_cons_ok core0_218_ok ?_
  refine all_cons_ok core0_219_ok ?_
  refine all_cons_ok core0_220_ok ?_
  refine all_cons_ok core0_221_ok ?_
  refine all_cons_ok core0_222_ok ?_
  refine all_cons_ok core0_223_ok ?_
  refine all_cons_ok core0_224_ok ?_
  refine all_cons_ok core0_225_ok ?_
  refine all_cons_ok core0_226_ok ?_
  refine all_cons_ok core0_227_ok ?_
  refine all_cons_ok core0_228_ok ?_
  refine all_cons_ok core0_229_ok ?_
  refine all_cons_ok core0_230_ok ?_
  refine all_cons_ok core0_231_ok ?_
  refine all_cons_ok core0_232_ok ?_
  refine all_cons_ok core0_233_ok ?_
  refine all_cons_ok core0_234_ok ?_
  refine all_cons_ok core0_235_ok ?_
  refine all_cons_ok core0_236_ok ?_
  refine all_cons_ok core0_237_ok ?_
  refine all_cons_ok core0_238_ok ?_
  refine all_cons_ok core0_239_ok ?_
  refine all_cons_ok core0_240_ok ?_
  refine all_cons_ok core0_241_ok ?_
  refine all_cons_ok core0_242_ok ?_
  refine all_cons_ok core0_243_ok ?_
  refine all_cons_ok core0_244_ok ?_
  refine all_cons_ok core0_245_ok ?_
  refine all_cons_ok core0_246_ok ?_
  refine all_cons_ok core0_247_ok ?_
  refine all_cons_ok core0_248_ok ?_
  refine all_cons_ok core0_249_ok ?_
  refine all_cons_ok core0_250_ok ?_
  refine all_cons_ok core0_251_ok ?_
  refine all_cons_ok core0_252_ok ?_
  refine all_cons_ok core0_253_ok ?_
  refine all_cons_ok core0_254_ok ?_
  refine all_cons_ok core0_255_ok ?_
  refine all_cons_ok core0_256_ok ?_
  refine all_cons_ok core0_257_ok ?_
  refine all_cons_ok core0_258_ok ?_
  refine all_cons_ok core0_259_ok ?_
  refine all_cons_ok core0_260_ok ?_
  refine all_cons_ok core0_261_ok ?_
  refine all_cons_ok core0_262_ok ?_
  refine all_cons_ok core0_263_ok ?_
  refine all_cons_ok core0_264_ok ?_
  refine all_cons_ok core0_265_ok ?_
  refine all_cons_ok core0_266_ok ?_
  refine all_cons_ok core0_267_ok ?_
  refine all_cons_ok core0_268_ok ?_
  refine all_cons_ok core0_269_ok ?_
  refine all_cons_ok core0_270_ok ?_
  refine all_cons_ok core0_271_ok ?_
  refine all_cons_ok core0_272_ok ?_
  refine all_cons_ok core0_273_ok ?_
  refine all_cons_ok core0_274_ok ?_
  refine all_cons_ok core0_275_ok ?_
  refine all_cons_ok core0_276_ok ?_
  refine all_cons_ok core0_277_ok ?_
  refine all_cons_ok core0_278_ok ?_
  refine all_cons_ok core0_279_ok ?_
  refine all_cons_ok core0_280_ok ?_
  refine all_cons_ok core0_281_ok ?_
  refine all_cons_ok core0_282_ok ?_
  rfl

end Erdos361.Certificates.Row26Left.RatedWidths
