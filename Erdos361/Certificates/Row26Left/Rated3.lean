module

public import Erdos361.Certificates.Row26Left.RatedSettings

/-! # Width certificates at rate 71/200 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths

def core3_0 : CoreCert :=
  ⟨1, [0, 2, 3, 4], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_0_ok : coreOK (setting 71 200 13) start finish core3_0 = true := by
  apply direct_ok <;> decide +kernel

def core3_1 : CoreCert :=
  ⟨1, [0, 2, 3, 5], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_1_ok : coreOK (setting 71 200 13) start finish core3_1 = true := by
  apply direct_ok <;> decide +kernel

def core3_2 : CoreCert :=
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

private theorem core3_2_ok : coreOK (setting 71 200 13) start finish core3_2 = true := by decide +kernel

def core3_3 : CoreCert :=
  ⟨1, [0, 2, 5, 8], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (3, .packing (some (2, 1))), (5, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core3_3_ok : coreOK (setting 71 200 13) start finish core3_3 = true := by
  apply direct_ok <;> decide +kernel

def core3_4 : CoreCert :=
  ⟨1, [0, 3, 5, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_4_ok : coreOK (setting 71 200 13) start finish core3_4 = true := by
  apply direct_ok <;> decide +kernel

def core3_5 : CoreCert :=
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

private theorem core3_5_ok : coreOK (setting 71 200 13) start finish core3_5 = true := by decide +kernel

def core3_6 : CoreCert :=
  ⟨1, [0, 4, 8, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (8, .packing (some (2, 2)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (8, .packing (some (2, 2))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (9, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (12, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (1, 3))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (12, .packing (some (3, 1)))], (some ⟨[4, 12], false, 2⟩), 1, true⟩]]⟩

private theorem core3_6_ok : coreOK (setting 71 200 13) start finish core3_6 = true := by decide +kernel

def core3_7 : CoreCert :=
  ⟨1, [0, 5, 6, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_7_ok : coreOK (setting 71 200 13) start finish core3_7 = true := by
  apply direct_ok <;> decide +kernel

def core3_8 : CoreCert :=
  ⟨1, [0, 5, 6, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .symmetric 11 (some (8, 1))), (7, .packing (some (2, 1))), (11, .packing (some (2, 1))), (12, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core3_8_ok : coreOK (setting 71 200 13) start finish core3_8 = true := by
  apply direct_ok <;> decide +kernel

def core3_9 : CoreCert :=
  ⟨1, [0, 5, 8, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (8, .symmetric 5 (some (4, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_9_ok : coreOK (setting 71 200 13) start finish core3_9 = true := by
  apply direct_ok <;> decide +kernel

def core3_10 : CoreCert :=
  ⟨1, [0, 5, 8, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (8, .packing (some (2, 2))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_10_ok : coreOK (setting 71 200 13) start finish core3_10 = true := by
  apply direct_ok <;> decide +kernel

def core3_11 : CoreCert :=
  ⟨1, [0, 6, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (5, 1))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_11_ok : coreOK (setting 71 200 13) start finish core3_11 = true := by
  apply direct_ok <;> decide +kernel

def core3_12 : CoreCert :=
  ⟨1, [0, 6, 11, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 2))), (7, .packing (some (2, 1))), (11, .packing (some (2, 2))), (12, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_12_ok : coreOK (setting 71 200 13) start finish core3_12 = true := by
  apply direct_ok <;> decide +kernel

def core3_13 : CoreCert :=
  ⟨1, [0, 8, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_13_ok : coreOK (setting 71 200 13) start finish core3_13 = true := by
  apply direct_ok <;> decide +kernel

def core3_14 : CoreCert :=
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

private theorem core3_14_ok : coreOK (setting 71 200 13) start finish core3_14 = true := by decide +kernel

def core3_15 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .symmetric 6 (some (5, 1))), (7, .packing (some (2, 1))), (11, .symmetric 12 (some (9, 1))), (12, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_15_ok : coreOK (setting 71 200 16) start finish core3_15 = true := by
  apply direct_ok <;> decide +kernel

def core3_16 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_16_ok : coreOK (setting 71 200 16) start finish core3_16 = true := by
  apply direct_ok <;> decide +kernel

def core3_17 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_17_ok : coreOK (setting 71 200 16) start finish core3_17 = true := by
  apply direct_ok <;> decide +kernel

def core3_18 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_18_ok : coreOK (setting 71 200 16) start finish core3_18 = true := by
  apply direct_ok <;> decide +kernel

def core3_19 : CoreCert :=
  ⟨4, [0, 1, 5, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_19_ok : coreOK (setting 71 200 16) start finish core3_19 = true := by
  apply direct_ok <;> decide +kernel

def core3_20 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (4, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_20_ok : coreOK (setting 71 200 16) start finish core3_20 = true := by
  apply direct_ok <;> decide +kernel

def core3_21 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (2, 2))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_21_ok : coreOK (setting 71 200 16) start finish core3_21 = true := by
  apply direct_ok <;> decide +kernel

def core3_22 : CoreCert :=
  ⟨4, [0, 1, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_22_ok : coreOK (setting 71 200 16) start finish core3_22 = true := by
  apply direct_ok <;> decide +kernel

def core3_23 : CoreCert :=
  ⟨4, [0, 1, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_23_ok : coreOK (setting 71 200 16) start finish core3_23 = true := by
  apply direct_ok <;> decide +kernel

def core3_24 : CoreCert :=
  ⟨4, [0, 1, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core3_24_ok : coreOK (setting 71 200 16) start finish core3_24 = true := by
  apply direct_ok <;> decide +kernel

def core3_25 : CoreCert :=
  ⟨4, [0, 1, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_25_ok : coreOK (setting 71 200 16) start finish core3_25 = true := by
  apply direct_ok <;> decide +kernel

def core3_26 : CoreCert :=
  ⟨4, [0, 1, 9, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_26_ok : coreOK (setting 71 200 16) start finish core3_26 = true := by
  apply direct_ok <;> decide +kernel

def core3_27 : CoreCert :=
  ⟨4, [0, 1, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_27_ok : coreOK (setting 71 200 16) start finish core3_27 = true := by
  apply direct_ok <;> decide +kernel

def core3_28 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .symmetric 6 (some (5, 1))), (15, .symmetric 12 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core3_28_ok : coreOK (setting 71 200 16) start finish core3_28 = true := by
  apply direct_ok <;> decide +kernel

def core3_29 : CoreCert :=
  ⟨4, [0, 3, 5, 6, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_29_ok : coreOK (setting 71 200 16) start finish core3_29 = true := by
  apply direct_ok <;> decide +kernel

def core3_30 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_30_ok : coreOK (setting 71 200 16) start finish core3_30 = true := by
  apply direct_ok <;> decide +kernel

def core3_31 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_31_ok : coreOK (setting 71 200 16) start finish core3_31 = true := by
  apply direct_ok <;> decide +kernel

def core3_32 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_32_ok : coreOK (setting 71 200 16) start finish core3_32 = true := by
  apply direct_ok <;> decide +kernel

def core3_33 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_33_ok : coreOK (setting 71 200 16) start finish core3_33 = true := by
  apply direct_ok <;> decide +kernel

def core3_34 : CoreCert :=
  ⟨4, [0, 3, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_34_ok : coreOK (setting 71 200 16) start finish core3_34 = true := by
  apply direct_ok <;> decide +kernel

def core3_35 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 12 (some (9, 1))), (6, .symmetric 6 (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_35_ok : coreOK (setting 71 200 16) start finish core3_35 = true := by
  apply direct_ok <;> decide +kernel

def core3_36 : CoreCert :=
  ⟨4, [0, 3, 7, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_36_ok : coreOK (setting 71 200 16) start finish core3_36 = true := by
  apply direct_ok <;> decide +kernel

def core3_37 : CoreCert :=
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

private theorem core3_37_ok : coreOK (setting 71 200 16) start finish core3_37 = true := by decide +kernel

def core3_38 : CoreCert :=
  ⟨4, [0, 3, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (2, 2))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_38_ok : coreOK (setting 71 200 16) start finish core3_38 = true := by
  apply direct_ok <;> decide +kernel

def core3_39 : CoreCert :=
  ⟨4, [0, 3, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_39_ok : coreOK (setting 71 200 16) start finish core3_39 = true := by
  apply direct_ok <;> decide +kernel

def core3_40 : CoreCert :=
  ⟨4, [0, 3, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_40_ok : coreOK (setting 71 200 16) start finish core3_40 = true := by
  apply direct_ok <;> decide +kernel

def core3_41 : CoreCert :=
  ⟨4, [0, 5, 6, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (5, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_41_ok : coreOK (setting 71 200 16) start finish core3_41 = true := by
  apply direct_ok <;> decide +kernel

def core3_42 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 12 (some (9, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (14, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_42_ok : coreOK (setting 71 200 16) start finish core3_42 = true := by
  apply direct_ok <;> decide +kernel

def core3_43 : CoreCert :=
  ⟨4, [0, 5, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (4, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_43_ok : coreOK (setting 71 200 16) start finish core3_43 = true := by
  apply direct_ok <;> decide +kernel

def core3_44 : CoreCert :=
  ⟨4, [0, 7, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_44_ok : coreOK (setting 71 200 16) start finish core3_44 = true := by
  apply direct_ok <;> decide +kernel

def core3_45 : CoreCert :=
  ⟨8, [0, 1, 2, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (9, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_45_ok : coreOK (setting 71 200 16) start finish core3_45 = true := by
  apply direct_ok <;> decide +kernel

def core3_46 : CoreCert :=
  ⟨8, [0, 1, 2, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_46_ok : coreOK (setting 71 200 16) start finish core3_46 = true := by
  apply direct_ok <;> decide +kernel

def core3_47 : CoreCert :=
  ⟨8, [0, 1, 2, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core3_47_ok : coreOK (setting 71 200 16) start finish core3_47 = true := by
  apply direct_ok <;> decide +kernel

def core3_48 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_48_ok : coreOK (setting 71 200 16) start finish core3_48 = true := by
  apply direct_ok <;> decide +kernel

def core3_49 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_49_ok : coreOK (setting 71 200 16) start finish core3_49 = true := by
  apply direct_ok <;> decide +kernel

def core3_50 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_50_ok : coreOK (setting 71 200 16) start finish core3_50 = true := by
  apply direct_ok <;> decide +kernel

def core3_51 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_51_ok : coreOK (setting 71 200 16) start finish core3_51 = true := by
  apply direct_ok <;> decide +kernel

def core3_52 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_52_ok : coreOK (setting 71 200 16) start finish core3_52 = true := by
  apply direct_ok <;> decide +kernel

def core3_53 : CoreCert :=
  ⟨8, [0, 1, 3, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_53_ok : coreOK (setting 71 200 16) start finish core3_53 = true := by
  apply direct_ok <;> decide +kernel

def core3_54 : CoreCert :=
  ⟨8, [0, 1, 3, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core3_54_ok : coreOK (setting 71 200 16) start finish core3_54 = true := by
  apply direct_ok <;> decide +kernel

def core3_55 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_55_ok : coreOK (setting 71 200 16) start finish core3_55 = true := by
  apply direct_ok <;> decide +kernel

def core3_56 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .packing (some (2, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .packing (some (2, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_56_ok : coreOK (setting 71 200 16) start finish core3_56 = true := by
  apply direct_ok <;> decide +kernel

def core3_57 : CoreCert :=
  ⟨8, [0, 1, 5, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_57_ok : coreOK (setting 71 200 16) start finish core3_57 = true := by
  apply direct_ok <;> decide +kernel

def core3_58 : CoreCert :=
  ⟨8, [0, 1, 5, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_58_ok : coreOK (setting 71 200 16) start finish core3_58 = true := by
  apply direct_ok <;> decide +kernel

def core3_59 : CoreCert :=
  ⟨8, [0, 1, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_59_ok : coreOK (setting 71 200 16) start finish core3_59 = true := by
  apply direct_ok <;> decide +kernel

def core3_60 : CoreCert :=
  ⟨8, [0, 1, 9, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_60_ok : coreOK (setting 71 200 16) start finish core3_60 = true := by
  apply direct_ok <;> decide +kernel

def core3_61 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 8 (some (6, 1))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_61_ok : coreOK (setting 71 200 16) start finish core3_61 = true := by
  apply direct_ok <;> decide +kernel

def core3_62 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_62_ok : coreOK (setting 71 200 16) start finish core3_62 = true := by
  apply direct_ok <;> decide +kernel

def core3_63 : CoreCert :=
  ⟨8, [0, 2, 5, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (7, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_63_ok : coreOK (setting 71 200 16) start finish core3_63 = true := by
  apply direct_ok <;> decide +kernel

def core3_64 : CoreCert :=
  ⟨8, [0, 2, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_64_ok : coreOK (setting 71 200 16) start finish core3_64 = true := by
  apply direct_ok <;> decide +kernel

def core3_65 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 1))), (7, .symmetric 8 (some (6, 1))), (9, .symmetric 8 (some (6, 1))), (11, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_65_ok : coreOK (setting 71 200 16) start finish core3_65 = true := by
  apply direct_ok <;> decide +kernel

def core3_66 : CoreCert :=
  ⟨8, [0, 3, 6, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (2, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_66_ok : coreOK (setting 71 200 16) start finish core3_66 = true := by
  apply direct_ok <;> decide +kernel

def core3_67 : CoreCert :=
  ⟨8, [0, 3, 6, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 1))), (9, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core3_67_ok : coreOK (setting 71 200 16) start finish core3_67 = true := by
  apply direct_ok <;> decide +kernel

def core3_68 : CoreCert :=
  ⟨8, [0, 3, 6, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (9, .packing (some (2, 1))), (11, .symmetric 8 (some (6, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_68_ok : coreOK (setting 71 200 16) start finish core3_68 = true := by
  apply direct_ok <;> decide +kernel

def core3_69 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_69_ok : coreOK (setting 71 200 16) start finish core3_69 = true := by
  apply direct_ok <;> decide +kernel

def core3_70 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_70_ok : coreOK (setting 71 200 16) start finish core3_70 = true := by
  apply direct_ok <;> decide +kernel

def core3_71 : CoreCert :=
  ⟨8, [0, 3, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .packing (some (2, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_71_ok : coreOK (setting 71 200 16) start finish core3_71 = true := by
  apply direct_ok <;> decide +kernel

def core3_72 : CoreCert :=
  ⟨8, [0, 3, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_72_ok : coreOK (setting 71 200 16) start finish core3_72 = true := by
  apply direct_ok <;> decide +kernel

def core3_73 : CoreCert :=
  ⟨8, [0, 3, 9, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (2, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core3_73_ok : coreOK (setting 71 200 16) start finish core3_73 = true := by
  apply direct_ok <;> decide +kernel

def core3_74 : CoreCert :=
  ⟨8, [0, 3, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_74_ok : coreOK (setting 71 200 16) start finish core3_74 = true := by
  apply direct_ok <;> decide +kernel

def core3_75 : CoreCert :=
  ⟨8, [0, 5, 6, 7, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_75_ok : coreOK (setting 71 200 16) start finish core3_75 = true := by
  apply direct_ok <;> decide +kernel

def core3_76 : CoreCert :=
  ⟨8, [0, 5, 6, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_76_ok : coreOK (setting 71 200 16) start finish core3_76 = true := by
  apply direct_ok <;> decide +kernel

def core3_77 : CoreCert :=
  ⟨8, [0, 5, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (6, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_77_ok : coreOK (setting 71 200 16) start finish core3_77 = true := by
  apply direct_ok <;> decide +kernel

def core3_78 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_78_ok : coreOK (setting 71 200 16) start finish core3_78 = true := by
  apply direct_ok <;> decide +kernel

def core3_79 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_79_ok : coreOK (setting 71 200 16) start finish core3_79 = true := by
  apply direct_ok <;> decide +kernel

def core3_80 : CoreCert :=
  ⟨8, [0, 5, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_80_ok : coreOK (setting 71 200 16) start finish core3_80 = true := by
  apply direct_ok <;> decide +kernel

def core3_81 : CoreCert :=
  ⟨8, [0, 5, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_81_ok : coreOK (setting 71 200 16) start finish core3_81 = true := by
  apply direct_ok <;> decide +kernel

def core3_82 : CoreCert :=
  ⟨8, [0, 6, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_82_ok : coreOK (setting 71 200 16) start finish core3_82 = true := by
  apply direct_ok <;> decide +kernel

def core3_83 : CoreCert :=
  ⟨8, [0, 6, 7, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (6, .symmetric 4 (some (3, 1))), (7, .symmetric 8 (some (6, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core3_83_ok : coreOK (setting 71 200 16) start finish core3_83 = true := by
  apply direct_ok <;> decide +kernel

def core3_84 : CoreCert :=
  ⟨8, [0, 7, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (7, .symmetric 8 (some (6, 1))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_84_ok : coreOK (setting 71 200 16) start finish core3_84 = true := by
  apply direct_ok <;> decide +kernel

def core3_85 : CoreCert :=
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

private theorem core3_85_ok : coreOK (setting 71 200 17) start finish core3_85 = true := by decide +kernel

def core3_86 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (5, 1))), (16, .symmetric 13 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core3_86_ok : coreOK (setting 71 200 17) start finish core3_86 = true := by
  apply direct_ok <;> decide +kernel

def core3_87 : CoreCert :=
  ⟨7, [0, 1, 2, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1))), (16, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core3_87_ok : coreOK (setting 71 200 17) start finish core3_87 = true := by
  apply direct_ok <;> decide +kernel

def core3_88 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_88_ok : coreOK (setting 71 200 17) start finish core3_88 = true := by
  apply direct_ok <;> decide +kernel

def core3_89 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (9, 1))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_89_ok : coreOK (setting 71 200 17) start finish core3_89 = true := by
  apply direct_ok <;> decide +kernel

def core3_90 : CoreCert :=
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

private theorem core3_90_ok : coreOK (setting 71 200 17) start finish core3_90 = true := by decide +kernel

def core3_91 : CoreCert :=
  ⟨6, [0, 1, 9, 10, 11, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (1, 3))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_91_ok : coreOK (setting 71 200 18) start finish core3_91 = true := by
  apply direct_ok <;> decide +kernel

def core3_92 : CoreCert :=
  ⟨6, [0, 4, 5, 9, 13, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (9, .packing (some (1, 3))), (13, .packing (some (2, 2))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_92_ok : coreOK (setting 71 200 18) start finish core3_92 = true := by
  apply direct_ok <;> decide +kernel

def core3_93 : CoreCert :=
  ⟨6, [0, 5, 7, 9, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_93_ok : coreOK (setting 71 200 18) start finish core3_93 = true := by
  apply direct_ok <;> decide +kernel

def core3_94 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 6], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_94_ok : coreOK (setting 71 200 19) start finish core3_94 = true := by
  apply direct_ok <;> decide +kernel

def core3_95 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_95_ok : coreOK (setting 71 200 19) start finish core3_95 = true := by
  apply direct_ok <;> decide +kernel

def core3_96 : CoreCert :=
  ⟨1, [0, 2, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (11, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_96_ok : coreOK (setting 71 200 19) start finish core3_96 = true := by
  apply direct_ok <;> decide +kernel

def core3_97 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_97_ok : coreOK (setting 71 200 19) start finish core3_97 = true := by
  apply direct_ok <;> decide +kernel

def core3_98 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 15, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (4, 1))), (17, .symmetric 9 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core3_98_ok : coreOK (setting 71 200 19) start finish core3_98 = true := by
  apply direct_ok <;> decide +kernel

def core3_99 : CoreCert :=
  ⟨1, [0, 2, 5, 7, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 11 (some (8, 1))), (9, .packing (some (2, 1))), (12, .symmetric 8 (some (6, 1))), (14, .packing (some (4, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_99_ok : coreOK (setting 71 200 19) start finish core3_99 = true := by
  apply direct_ok <;> decide +kernel

def core3_100 : CoreCert :=
  ⟨1, [0, 2, 7, 8, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (8, .packing (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_100_ok : coreOK (setting 71 200 19) start finish core3_100 = true := by
  apply direct_ok <;> decide +kernel

def core3_101 : CoreCert :=
  ⟨1, [0, 2, 7, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (2, 1))), (12, .packing (some (2, 2))), (14, .packing (some (4, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_101_ok : coreOK (setting 71 200 19) start finish core3_101 = true := by
  apply direct_ok <;> decide +kernel

def core3_102 : CoreCert :=
  ⟨1, [0, 3, 4, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 5 (some (4, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 1))), (11, .symmetric 7 (some (5, 1))), (15, .symmetric 14 (some (10, 1))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_102_ok : coreOK (setting 71 200 19) start finish core3_102 = true := by
  apply direct_ok <;> decide +kernel

def core3_103 : CoreCert :=
  ⟨1, [0, 3, 5, 8, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .symmetric 12 (some (9, 1))), (11, .symmetric 7 (some (5, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_103_ok : coreOK (setting 71 200 19) start finish core3_103 = true := by
  apply direct_ok <;> decide +kernel

def core3_104 : CoreCert :=
  ⟨1, [0, 3, 6, 9, 12, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))), (9, .packing (some (3, 1))), (10, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_104_ok : coreOK (setting 71 200 19) start finish core3_104 = true := by
  apply direct_ok <;> decide +kernel

def core3_105 : CoreCert :=
  ⟨1, [0, 3, 7, 8, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (11, .symmetric 7 (some (5, 1))), (15, .packing (some (1, 3))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_105_ok : coreOK (setting 71 200 19) start finish core3_105 = true := by
  apply direct_ok <;> decide +kernel

def core3_106 : CoreCert :=
  ⟨1, [0, 4, 5, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 1))), (9, .packing (some (6, 1))), (13, .packing (some (3, 1))), (14, .symmetric 15 (some (11, 1))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_106_ok : coreOK (setting 71 200 19) start finish core3_106 = true := by
  apply direct_ok <;> decide +kernel

def core3_107 : CoreCert :=
  ⟨1, [0, 4, 7, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (7, .packing (some (3, 1))), (8, .packing (some (2, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_107_ok : coreOK (setting 71 200 19) start finish core3_107 = true := by
  apply direct_ok <;> decide +kernel

def core3_108 : CoreCert :=
  ⟨1, [0, 5, 6, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (1, 3))), (7, .packing (some (2, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (3, 1))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_108_ok : coreOK (setting 71 200 19) start finish core3_108 = true := by
  apply direct_ok <;> decide +kernel

def core3_109 : CoreCert :=
  ⟨1, [0, 5, 7, 9, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .symmetric 8 (some (1, 3))), (14, .packing (some (5, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core3_109_ok : coreOK (setting 71 200 19) start finish core3_109 = true := by
  apply direct_ok <;> decide +kernel

def core3_110 : CoreCert :=
  ⟨1, [0, 5, 7, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_110_ok : coreOK (setting 71 200 19) start finish core3_110 = true := by
  apply direct_ok <;> decide +kernel

def core3_111 : CoreCert :=
  ⟨1, [0, 5, 8, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (9, .packing (some (1, 3))), (14, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_111_ok : coreOK (setting 71 200 19) start finish core3_111 = true := by
  apply direct_ok <;> decide +kernel

def core3_112 : CoreCert :=
  ⟨1, [0, 7, 8, 9, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (4, 1))), (9, .packing (some (2, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 1))), (17, .packing (some (3, 1))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_112_ok : coreOK (setting 71 200 19) start finish core3_112 = true := by
  apply direct_ok <;> decide +kernel

def core3_113 : CoreCert :=
  ⟨1, [0, 7, 8, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_113_ok : coreOK (setting 71 200 19) start finish core3_113 = true := by
  apply direct_ok <;> decide +kernel

def core3_114 : CoreCert :=
  ⟨1, [0, 7, 9, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .packing (some (2, 2))), (14, .packing (some (5, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_114_ok : coreOK (setting 71 200 19) start finish core3_114 = true := by
  apply direct_ok <;> decide +kernel

def core3_115 : CoreCert :=
  ⟨1, [0, 8, 9, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_115_ok : coreOK (setting 71 200 19) start finish core3_115 = true := by
  apply direct_ok <;> decide +kernel

def core3_116 : CoreCert :=
  ⟨1, [0, 12, 14, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (2, 2))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_116_ok : coreOK (setting 71 200 19) start finish core3_116 = true := by
  apply direct_ok <;> decide +kernel

def core3_117 : CoreCert :=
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

private theorem core3_117_ok : coreOK (setting 71 200 19) start finish core3_117 = true := by decide +kernel

def core3_118 : CoreCert :=
  ⟨1, [0, 16, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .symmetric 22 (some (15, 1)))], (some ⟨[16, 16, 21], false, 1⟩), 2, true⟩]]⟩

private theorem core3_118_ok : coreOK (setting 71 200 23) start finish core3_118 = true := by decide +kernel

def core3_119 : CoreCert :=
  ⟨4, [0, 1, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .symmetric 19 (some (13, 1)))], (some ⟨[17, 22], false, 2⟩), 1, true⟩]]⟩

private theorem core3_119_ok : coreOK (setting 71 200 23) start finish core3_119 = true := by decide +kernel

def core3_120 : CoreCert :=
  ⟨7, [0, 1, 2, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (20, .packing (some (4, 1))), (21, .symmetric 8 (some (6, 1))), (22, .symmetric 16 (some (11, 1)))], none, 1, false⟩]]⟩

private theorem core3_120_ok : coreOK (setting 71 200 23) start finish core3_120 = true := by
  apply direct_ok <;> decide +kernel

def core3_121 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .packing (some (5, 1))), (22, .symmetric 13 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core3_121_ok : coreOK (setting 71 200 23) start finish core3_121 = true := by
  apply direct_ok <;> decide +kernel

def core3_122 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (9, 1))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .symmetric 5 (some (4, 1))), (22, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core3_122_ok : coreOK (setting 71 200 23) start finish core3_122 = true := by
  apply direct_ok <;> decide +kernel

def core3_123 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 16 (some (11, 1))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_123_ok : coreOK (setting 71 200 23) start finish core3_123 = true := by
  apply direct_ok <;> decide +kernel

def core3_124 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 19 (some (13, 1))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], (some ⟨[1, 6], false, 2⟩), 1, true⟩]]⟩

private theorem core3_124_ok : coreOK (setting 71 200 23) start finish core3_124 = true := by decide +kernel

def core3_125 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 22 (some (15, 1))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], (some ⟨[1, 7, 7], false, 1⟩), 1, true⟩]]⟩

private theorem core3_125_ok : coreOK (setting 71 200 23) start finish core3_125 = true := by decide +kernel

def core3_126 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (4, 2))), (14, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_126_ok : coreOK (setting 71 200 24) start finish core3_126 = true := by
  apply direct_ok <;> decide +kernel

def core3_127 : CoreCert :=
  ⟨12, [0, 2, 7, 9, 14, 16, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (4, 2))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (16, .packing (some (2, 2))), (19, .packing (some (4, 2))), (21, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_127_ok : coreOK (setting 71 200 24) start finish core3_127 = true := by
  apply direct_ok <;> decide +kernel

def core3_128 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 15, 17, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (5, .packing (some (4, 2))), (8, .packing (some (2, 2))), (10, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (17, .packing (some (4, 2))), (22, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_128_ok : coreOK (setting 71 200 24) start finish core3_128 = true := by
  apply direct_ok <;> decide +kernel

def core3_129 : CoreCert :=
  ⟨12, [0, 8, 9, 10, 11, 21, 22, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (11, .packing (some (4, 2))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 2))), (23, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core3_129_ok : coreOK (setting 71 200 24) start finish core3_129 = true := by
  apply direct_ok <;> decide +kernel

def core3_130 : CoreCert :=
  ⟨2, [0, 3, 5, 7, 10, 12, 17, 19, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (5, 1))), (7, .symmetric 4 (some (3, 1))), (10, .packing (some (3, 1))), (12, .symmetric 11 (some (8, 1))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (24, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core3_130_ok : coreOK (setting 71 200 26) start finish core3_130 = true := by
  apply direct_ok <;> decide +kernel

def core3_131 : CoreCert :=
  ⟨4, [0, 1, 11, 12, 13, 14, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 9 (some (3, 2))), (13, .packing (some (1, 3))), (14, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (4, 1))), (25, .packing (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core3_131_ok : coreOK (setting 71 200 26) start finish core3_131 = true := by
  apply direct_ok <;> decide +kernel

def core3_132 : CoreCert :=
  ⟨6, [0, 1, 11, 12, 13, 14, 15, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 6 (some (2, 2))), (11, .packing (some (3, 1))), (12, .symmetric 7 (some (5, 1))), (13, .packing (some (1, 3))), (14, .symmetric 6 (some (2, 2))), (15, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_132_ok : coreOK (setting 71 200 26) start finish core3_132 = true := by
  apply direct_ok <;> decide +kernel

def core3_133 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9, 12, 14, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (12, .symmetric 5 (some (4, 1))), (14, .symmetric 8 (some (6, 1))), (19, .symmetric 10 (some (7, 1))), (21, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core3_133_ok : coreOK (setting 71 200 26) start finish core3_133 = true := by
  apply direct_ok <;> decide +kernel

def core3_134 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 13, 14, 15, 16, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 (some (7, 1))), (15, .packing (some (4, 1))), (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_134_ok : coreOK (setting 71 200 26) start finish core3_134 = true := by
  apply direct_ok <;> decide +kernel

def core3_135 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 12 (some (4, 2))), (2, .symmetric 6 (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 12 (some (4, 2))), (15, .symmetric 6 (some (2, 2))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_135_ok : coreOK (setting 71 200 26) start finish core3_135 = true := by
  apply direct_ok <;> decide +kernel

def core3_136 : CoreCert :=
  ⟨14, [0, 9, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 6 (some (2, 2))), (12, .symmetric 12 (some (4, 2))), (13, .packing (some (1, 3))), (23, .symmetric 4 (some (3, 1))), (24, .symmetric 6 (some (2, 2))), (25, .symmetric 12 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core3_136_ok : coreOK (setting 71 200 26) start finish core3_136 = true := by
  apply direct_ok <;> decide +kernel

def core3_137 : CoreCert :=
  ⟨16, [0, 1, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (4, 1))), (12, .symmetric 10 (some (7, 1))), (13, .packing (some (1, 3))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (4, 1))), (25, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core3_137_ok : coreOK (setting 71 200 26) start finish core3_137 = true := by
  apply direct_ok <;> decide +kernel

def core3_138 : CoreCert :=
  ⟨18, [0, 5, 7, 12, 14, 17, 19, 21, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (4, 1))), (7, .symmetric 10 (some (7, 1))), (12, .symmetric 8 (some (6, 1))), (14, .symmetric 5 (some (4, 1))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (21, .packing (some (3, 1))), (24, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_138_ok : coreOK (setting 71 200 26) start finish core3_138 = true := by
  apply direct_ok <;> decide +kernel

def core3_139 : CoreCert :=
  ⟨20, [0, 1, 2, 11, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 6 (some (2, 2))), (13, .packing (some (1, 3))), (14, .symmetric 7 (some (5, 1))), (15, .packing (some (3, 1))), (25, .symmetric 6 (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_139_ok : coreOK (setting 71 200 26) start finish core3_139 = true := by
  apply direct_ok <;> decide +kernel

def core3_140 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (7, 1))), (2, .packing (some (4, 1))), (3, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 9 (some (3, 2))), (15, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_140_ok : coreOK (setting 71 200 26) start finish core3_140 = true := by
  apply direct_ok <;> decide +kernel

def core3_141 : CoreCert :=
  ⟨24, [0, 2, 7, 9, 14, 16, 19, 21, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (4, 1))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (14, .symmetric 11 (some (8, 1))), (16, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (21, .packing (some (5, 1))), (23, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_141_ok : coreOK (setting 71 200 26) start finish core3_141 = true := by
  apply direct_ok <;> decide +kernel

def core3_142 : CoreCert :=
  ⟨1, [0, 20, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 (some (5, 1))), (26, .packing (some (4, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_142_ok : coreOK (setting 71 200 29) start finish core3_142 = true := by
  apply direct_ok <;> decide +kernel

def core3_143 : CoreCert :=
  ⟨4, [0, 1, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .packing (some (5, 1))), (26, .packing (some (3, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_143_ok : coreOK (setting 71 200 29) start finish core3_143 = true := by
  apply direct_ok <;> decide +kernel

def core3_144 : CoreCert :=
  ⟨7, [0, 1, 2, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_144_ok : coreOK (setting 71 200 29) start finish core3_144 = true := by
  apply direct_ok <;> decide +kernel

def core3_145 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_145_ok : coreOK (setting 71 200 29) start finish core3_145 = true := by
  apply direct_ok <;> decide +kernel

def core3_146 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_146_ok : coreOK (setting 71 200 29) start finish core3_146 = true := by
  apply direct_ok <;> decide +kernel

def core3_147 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (25, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .packing (some (5, 1))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_147_ok : coreOK (setting 71 200 29) start finish core3_147 = true := by
  apply direct_ok <;> decide +kernel

def core3_148 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .symmetric 5 (some (2, 2))), (28, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core3_148_ok : coreOK (setting 71 200 29) start finish core3_148 = true := by
  apply direct_ok <;> decide +kernel

def core3_149 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_149_ok : coreOK (setting 71 200 29) start finish core3_149 = true := by
  apply direct_ok <;> decide +kernel

def core3_150 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .symmetric 5 (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_150_ok : coreOK (setting 71 200 29) start finish core3_150 = true := by
  apply direct_ok <;> decide +kernel

def core3_151 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (4, 2))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_151_ok : coreOK (setting 71 200 29) start finish core3_151 = true := by
  apply direct_ok <;> decide +kernel

def core3_152 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11, 16, 17, 21, 22, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (4, 2))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (2, 2))), (27, .packing (some (4, 2))), (28, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_152_ok : coreOK (setting 71 200 32) start finish core3_152 = true := by
  apply direct_ok <;> decide +kernel

def core3_153 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 10, 14, 15, 19, 23, 24, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (4, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (15, .packing (some (3, 1))), (19, .packing (some (2, 2))), (23, .packing (some (1, 3))), (24, .packing (some (3, 1))), (28, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_153_ok : coreOK (setting 71 200 32) start finish core3_153 = true := by
  apply direct_ok <;> decide +kernel

def core3_154 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 16, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_154_ok : coreOK (setting 71 200 32) start finish core3_154 = true := by
  apply direct_ok <;> decide +kernel

def core3_155 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 17, 21, 24, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (5, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_155_ok : coreOK (setting 71 200 32) start finish core3_155 = true := by
  apply direct_ok <;> decide +kernel

def core3_156 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16, 17, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (5, 1))), (15, .packing (some (1, 3))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (5, 1))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_156_ok : coreOK (setting 71 200 32) start finish core3_156 = true := by
  apply direct_ok <;> decide +kernel

def core3_157 : CoreCert :=
  ⟨4, [0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (2, 2))), (28, .symmetric 7 (some (5, 1))), (29, .packing (some (4, 2))), (30, .packing (some (1, 3))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_157_ok : coreOK (setting 71 200 32) start finish core3_157 = true := by
  apply direct_ok <;> decide +kernel

def core3_158 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13, 16, 19, 22, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 2))), (6, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (4, 2))), (22, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_158_ok : coreOK (setting 71 200 32) start finish core3_158 = true := by
  apply direct_ok <;> decide +kernel

def core3_159 : CoreCert :=
  ⟨4, [0, 3, 7, 10, 14, 17, 21, 24, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (1, 3))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (4, 2))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (5, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_159_ok : coreOK (setting 71 200 32) start finish core3_159 = true := by
  apply direct_ok <;> decide +kernel

def core3_160 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 16, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_160_ok : coreOK (setting 71 200 32) start finish core3_160 = true := by
  apply direct_ok <;> decide +kernel

def core3_161 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 19, 23, 24, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (5, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_161_ok : coreOK (setting 71 200 32) start finish core3_161 = true := by
  apply direct_ok <;> decide +kernel

def core3_162 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14, 16, 21, 23, 25, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (5, 1))), (16, .packing (some (1, 3))), (21, .packing (some (3, 1))), (23, .packing (some (1, 3))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (30, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_162_ok : coreOK (setting 71 200 32) start finish core3_162 = true := by
  apply direct_ok <;> decide +kernel

def core3_163 : CoreCert :=
  ⟨4, [0, 7, 9, 11, 13, 15, 17, 24, 26, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .packing (some (4, 2))), (15, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (26, .packing (some (2, 2))), (28, .symmetric 7 (some (5, 1))), (30, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_163_ok : coreOK (setting 71 200 32) start finish core3_163 = true := by
  apply direct_ok <;> decide +kernel

def core3_164 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 17, 18, 19, 20, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (17, .packing (some (1, 3))), (18, .packing (some (3, 2))), (19, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_164_ok : coreOK (setting 71 200 32) start finish core3_164 = true := by
  apply direct_ok <;> decide +kernel

def core3_165 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_165_ok : coreOK (setting 71 200 32) start finish core3_165 = true := by
  apply direct_ok <;> decide +kernel

def core3_166 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_166_ok : coreOK (setting 71 200 32) start finish core3_166 = true := by
  apply direct_ok <;> decide +kernel

def core3_167 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_167_ok : coreOK (setting 71 200 32) start finish core3_167 = true := by
  apply direct_ok <;> decide +kernel

def core3_168 : CoreCert :=
  ⟨16, [0, 1, 4, 7, 10, 13, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (10, .packing (some (3, 2))), (13, .packing (some (1, 3))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_168_ok : coreOK (setting 71 200 32) start finish core3_168 = true := by
  apply direct_ok <;> decide +kernel

def core3_169 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_169_ok : coreOK (setting 71 200 32) start finish core3_169 = true := by
  apply direct_ok <;> decide +kernel

def core3_170 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_170_ok : coreOK (setting 71 200 32) start finish core3_170 = true := by
  apply direct_ok <;> decide +kernel

def core3_171 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 11, 12, 17, 22, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (6, .packing (some (3, 2))), (7, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (27, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_171_ok : coreOK (setting 71 200 32) start finish core3_171 = true := by
  apply direct_ok <;> decide +kernel

def core3_172 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 12, 13, 19, 20, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_172_ok : coreOK (setting 71 200 32) start finish core3_172 = true := by
  apply direct_ok <;> decide +kernel

def core3_173 : CoreCert :=
  ⟨16, [0, 1, 9, 10, 11, 12, 20, 21, 22, 23, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_173_ok : coreOK (setting 71 200 32) start finish core3_173 = true := by
  apply direct_ok <;> decide +kernel

def core3_174 : CoreCert :=
  ⟨16, [0, 2, 4, 9, 11, 13, 18, 20, 25, 27, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (1, 3))), (27, .packing (some (2, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_174_ok : coreOK (setting 71 200 32) start finish core3_174 = true := by
  apply direct_ok <;> decide +kernel

def core3_175 : CoreCert :=
  ⟨16, [0, 2, 4, 11, 13, 15, 17, 19, 21, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (1, 3))), (17, .packing (some (1, 3))), (19, .packing (some (2, 2))), (21, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core3_175_ok : coreOK (setting 71 200 32) start finish core3_175 = true := by
  apply direct_ok <;> decide +kernel

def core3_176 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 14, 18, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (11, .packing (some (2, 2))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (21, .packing (some (2, 2))), (25, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_176_ok : coreOK (setting 71 200 32) start finish core3_176 = true := by
  apply direct_ok <;> decide +kernel

def core3_177 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_177_ok : coreOK (setting 71 200 32) start finish core3_177 = true := by
  apply direct_ok <;> decide +kernel

def core3_178 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_178_ok : coreOK (setting 71 200 32) start finish core3_178 = true := by
  apply direct_ok <;> decide +kernel

def core3_179 : CoreCert :=
  ⟨16, [0, 3, 5, 7, 12, 14, 19, 21, 23, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core3_179_ok : coreOK (setting 71 200 32) start finish core3_179 = true := by
  apply direct_ok <;> decide +kernel

def core3_180 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_180_ok : coreOK (setting 71 200 32) start finish core3_180 = true := by
  apply direct_ok <;> decide +kernel

def core3_181 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 19, 22, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (1, 3))), (22, .packing (some (3, 2))), (25, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_181_ok : coreOK (setting 71 200 32) start finish core3_181 = true := by
  apply direct_ok <;> decide +kernel

def core3_182 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_182_ok : coreOK (setting 71 200 32) start finish core3_182 = true := by
  apply direct_ok <;> decide +kernel

def core3_183 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_183_ok : coreOK (setting 71 200 32) start finish core3_183 = true := by
  apply direct_ok <;> decide +kernel

def core3_184 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 10, 15, 20, 21, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (15, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (25, .packing (some (3, 1))), (26, .packing (some (3, 2))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_184_ok : coreOK (setting 71 200 32) start finish core3_184 = true := by
  apply direct_ok <;> decide +kernel

def core3_185 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 13, 14, 18, 19, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (9, .packing (some (1, 3))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (19, .packing (some (3, 1))), (23, .packing (some (1, 3))), (27, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_185_ok : coreOK (setting 71 200 32) start finish core3_185 = true := by
  apply direct_ok <;> decide +kernel

def core3_186 : CoreCert :=
  ⟨16, [0, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (1, 3))), (7, .packing (some (3, 1))), (10, .packing (some (3, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2))), (17, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_186_ok : coreOK (setting 71 200 32) start finish core3_186 = true := by
  apply direct_ok <;> decide +kernel

def core3_187 : CoreCert :=
  ⟨16, [0, 11, 12, 13, 14, 15, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (2, 2))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_187_ok : coreOK (setting 71 200 32) start finish core3_187 = true := by
  apply direct_ok <;> decide +kernel

def core3_188 : CoreCert :=
  ⟨2, [0, 5, 7, 9, 14, 16, 18, 23, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (3, 2))), (9, .packing (some (1, 3))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (23, .packing (some (3, 1))), (25, .packing (some (2, 2))), (27, .packing (some (4, 2))), (29, .symmetric 4 (some (3, 1))), (34, .packing (some (3, 1))), (36, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core3_188_ok : coreOK (setting 71 200 38) start finish core3_188 = true := by
  apply direct_ok <;> decide +kernel

def core3_189 : CoreCert :=
  ⟨4, [0, 1, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 5 (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_189_ok : coreOK (setting 71 200 38) start finish core3_189 = true := by
  apply direct_ok <;> decide +kernel

def core3_190 : CoreCert :=
  ⟨6, [0, 1, 15, 16, 17, 18, 19, 20, 21, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (15, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))), (21, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_190_ok : coreOK (setting 71 200 38) start finish core3_190 = true := by
  apply direct_ok <;> decide +kernel

def core3_191 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 11, 16, 18, 20, 25, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (16, .packing (some (3, 1))), (18, .packing (some (4, 2))), (20, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (3, 2))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_191_ok : coreOK (setting 71 200 38) start finish core3_191 = true := by
  apply direct_ok <;> decide +kernel

def core3_192 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 2))), (19, .packing (some (1, 3))), (20, .symmetric 10 (some (4, 2))), (21, .packing (some (2, 2))), (22, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core3_192_ok : coreOK (setting 71 200 38) start finish core3_192 = true := by
  apply direct_ok <;> decide +kernel

def core3_193 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .symmetric 7 (some (3, 2))), (19, .packing (some (1, 3))), (20, .packing (some (4, 2))), (21, .packing (some (2, 2))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core3_193_ok : coreOK (setting 71 200 38) start finish core3_193 = true := by
  apply direct_ok <;> decide +kernel

def core3_194 : CoreCert :=
  ⟨14, [0, 2, 4, 9, 11, 13, 18, 20, 22, 27, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (3, 2))), (4, .packing (some (3, 1))), (9, .symmetric 10 (some (4, 2))), (11, .packing (some (4, 2))), (13, .symmetric 4 (some (3, 1))), (18, .symmetric 5 (some (2, 2))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (27, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (2, 2))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_194_ok : coreOK (setting 71 200 38) start finish core3_194 = true := by
  apply direct_ok <;> decide +kernel

def core3_195 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))), (22, .packing (some (2, 2))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (37, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_195_ok : coreOK (setting 71 200 38) start finish core3_195 = true := by
  apply direct_ok <;> decide +kernel

def core3_196 : CoreCert :=
  ⟨18, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (4, 2))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_196_ok : coreOK (setting 71 200 38) start finish core3_196 = true := by
  apply direct_ok <;> decide +kernel

def core3_197 : CoreCert :=
  ⟨20, [0, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (4, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_197_ok : coreOK (setting 71 200 38) start finish core3_197 = true := by
  apply direct_ok <;> decide +kernel

def core3_198 : CoreCert :=
  ⟨22, [0, 1, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_198_ok : coreOK (setting 71 200 38) start finish core3_198 = true := by
  apply direct_ok <;> decide +kernel

def core3_199 : CoreCert :=
  ⟨24, [0, 5, 7, 9, 11, 16, 18, 20, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (20, .symmetric 5 (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (27, .packing (some (4, 2))), (29, .symmetric 10 (some (4, 2))), (34, .packing (some (3, 1))), (36, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core3_199_ok : coreOK (setting 71 200 38) start finish core3_199 = true := by
  apply direct_ok <;> decide +kernel

def core3_200 : CoreCert :=
  ⟨26, [0, 1, 2, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 2))), (2, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (4, 2))), (19, .packing (some (1, 3))), (20, .symmetric 7 (some (3, 2))), (21, .packing (some (3, 1))), (35, .symmetric 4 (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core3_200_ok : coreOK (setting 71 200 38) start finish core3_200 = true := by
  apply direct_ok <;> decide +kernel

def core3_201 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (2, 2))), (18, .symmetric 10 (some (4, 2))), (19, .packing (some (1, 3))), (20, .packing (some (3, 2))), (21, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .symmetric 5 (some (2, 2))), (37, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core3_201_ok : coreOK (setting 71 200 38) start finish core3_201 = true := by
  apply direct_ok <;> decide +kernel

def core3_202 : CoreCert :=
  ⟨30, [0, 2, 7, 9, 11, 13, 18, 20, 22, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (3, 2))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .packing (some (4, 2))), (22, .packing (some (3, 1))), (27, .packing (some (2, 2))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_202_ok : coreOK (setting 71 200 38) start finish core3_202 = true := by
  apply direct_ok <;> decide +kernel

def core3_203 : CoreCert :=
  ⟨32, [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (2, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (37, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core3_203_ok : coreOK (setting 71 200 38) start finish core3_203 = true := by
  apply direct_ok <;> decide +kernel

def core3_204 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (3, 1))), (18, .symmetric 4 (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))), (22, .symmetric 5 (some (2, 2))), (23, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_204_ok : coreOK (setting 71 200 38) start finish core3_204 = true := by
  apply direct_ok <;> decide +kernel

def core3_205 : CoreCert :=
  ⟨36, [0, 2, 4, 9, 11, 13, 15, 20, 22, 24, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (4, 2))), (13, .packing (some (2, 2))), (15, .packing (some (3, 1))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (24, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (3, 2))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_205_ok : coreOK (setting 71 200 38) start finish core3_205 = true := by
  apply direct_ok <;> decide +kernel

def core3_206 : CoreCert :=
  ⟨1, [0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .symmetric 4 (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_206_ok : coreOK (setting 71 200 41) start finish core3_206 = true := by
  apply direct_ok <;> decide +kernel

def core3_207 : CoreCert :=
  ⟨4, [0, 1, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_207_ok : coreOK (setting 71 200 41) start finish core3_207 = true := by
  apply direct_ok <;> decide +kernel

def core3_208 : CoreCert :=
  ⟨7, [0, 1, 2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_208_ok : coreOK (setting 71 200 41) start finish core3_208 = true := by
  apply direct_ok <;> decide +kernel

def core3_209 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_209_ok : coreOK (setting 71 200 41) start finish core3_209 = true := by
  apply direct_ok <;> decide +kernel

def core3_210 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (2, 2))), (37, .symmetric 7 (some (5, 1))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_210_ok : coreOK (setting 71 200 41) start finish core3_210 = true := by
  apply direct_ok <;> decide +kernel

def core3_211 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (5, 1))), (38, .packing (some (3, 2))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_211_ok : coreOK (setting 71 200 41) start finish core3_211 = true := by
  apply direct_ok <;> decide +kernel

def core3_212 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_212_ok : coreOK (setting 71 200 41) start finish core3_212 = true := by
  apply direct_ok <;> decide +kernel

def core3_213 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_213_ok : coreOK (setting 71 200 41) start finish core3_213 = true := by
  apply direct_ok <;> decide +kernel

def core3_214 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (3, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_214_ok : coreOK (setting 71 200 41) start finish core3_214 = true := by
  apply direct_ok <;> decide +kernel

def core3_215 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (5, 1))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_215_ok : coreOK (setting 71 200 41) start finish core3_215 = true := by
  apply direct_ok <;> decide +kernel

def core3_216 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_216_ok : coreOK (setting 71 200 41) start finish core3_216 = true := by
  apply direct_ok <;> decide +kernel

def core3_217 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_217_ok : coreOK (setting 71 200 41) start finish core3_217 = true := by
  apply direct_ok <;> decide +kernel

def core3_218 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (5, 1))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_218_ok : coreOK (setting 71 200 41) start finish core3_218 = true := by
  apply direct_ok <;> decide +kernel

def core3_219 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_219_ok : coreOK (setting 71 200 41) start finish core3_219 = true := by
  apply direct_ok <;> decide +kernel

def core3_220 : CoreCert :=
  ⟨1, [0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (5, 1))), (41, .packing (some (3, 2))), (42, .packing (some (1, 3))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_220_ok : coreOK (setting 71 200 47) start finish core3_220 = true := by
  apply direct_ok <;> decide +kernel

def core3_221 : CoreCert :=
  ⟨4, [0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (5, 1))), (41, .packing (some (5, 1))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_221_ok : coreOK (setting 71 200 47) start finish core3_221 = true := by
  apply direct_ok <;> decide +kernel

def core3_222 : CoreCert :=
  ⟨7, [0, 1, 2, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (5, 1))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_222_ok : coreOK (setting 71 200 47) start finish core3_222 = true := by
  apply direct_ok <;> decide +kernel

def core3_223 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (5, 1))), (42, .packing (some (5, 1))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_223_ok : coreOK (setting 71 200 47) start finish core3_223 = true := by
  apply direct_ok <;> decide +kernel

def core3_224 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (2, 2))), (41, .packing (some (2, 2))), (42, .packing (some (5, 1))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_224_ok : coreOK (setting 71 200 47) start finish core3_224 = true := by
  apply direct_ok <;> decide +kernel

def core3_225 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (5, 1))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_225_ok : coreOK (setting 71 200 47) start finish core3_225 = true := by
  apply direct_ok <;> decide +kernel

def core3_226 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (2, 2))), (43, .symmetric 7 (some (5, 1))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_226_ok : coreOK (setting 71 200 47) start finish core3_226 = true := by
  apply direct_ok <;> decide +kernel

def core3_227 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (2, 2))), (43, .packing (some (5, 1))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_227_ok : coreOK (setting 71 200 47) start finish core3_227 = true := by
  apply direct_ok <;> decide +kernel

def core3_228 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (5, 1))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_228_ok : coreOK (setting 71 200 47) start finish core3_228 = true := by
  apply direct_ok <;> decide +kernel

def core3_229 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (5, 1))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_229_ok : coreOK (setting 71 200 47) start finish core3_229 = true := by
  apply direct_ok <;> decide +kernel

def core3_230 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .symmetric 4 (some (3, 1))), (44, .packing (some (2, 2))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_230_ok : coreOK (setting 71 200 47) start finish core3_230 = true := by
  apply direct_ok <;> decide +kernel

def core3_231 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (43, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (5, 1))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_231_ok : coreOK (setting 71 200 47) start finish core3_231 = true := by
  apply direct_ok <;> decide +kernel

def core3_232 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (5, 1))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (2, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core3_232_ok : coreOK (setting 71 200 47) start finish core3_232 = true := by
  apply direct_ok <;> decide +kernel

def core3_233 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (45, .packing (some (3, 1))), (46, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core3_233_ok : coreOK (setting 71 200 47) start finish core3_233 = true := by
  apply direct_ok <;> decide +kernel

def core3_234 : CoreCert :=
  ⟨43, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (5, 1))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (46, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_234_ok : coreOK (setting 71 200 47) start finish core3_234 = true := by
  apply direct_ok <;> decide +kernel

def core3_235 : CoreCert :=
  ⟨46, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (1, 3))), (6, .packing (some (3, 2))), (7, .packing (some (5, 1))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core3_235_ok : coreOK (setting 71 200 47) start finish core3_235 = true := by
  apply direct_ok <;> decide +kernel

def certs3 : List (ℕ × CoreCert) :=
  [(13, core3_0), (13, core3_1), (13, core3_2), (13, core3_3), (13, core3_4), (13, core3_5), (13, core3_6),
   (13, core3_7), (13, core3_8), (13, core3_9), (13, core3_10), (13, core3_11), (13, core3_12), (13, core3_13),
   (13, core3_14), (16, core3_15), (16, core3_16), (16, core3_17), (16, core3_18), (16, core3_19), (16, core3_20),
   (16, core3_21), (16, core3_22), (16, core3_23), (16, core3_24), (16, core3_25), (16, core3_26), (16, core3_27),
   (16, core3_28), (16, core3_29), (16, core3_30), (16, core3_31), (16, core3_32), (16, core3_33), (16, core3_34),
   (16, core3_35), (16, core3_36), (16, core3_37), (16, core3_38), (16, core3_39), (16, core3_40), (16, core3_41),
   (16, core3_42), (16, core3_43), (16, core3_44), (16, core3_45), (16, core3_46), (16, core3_47), (16, core3_48),
   (16, core3_49), (16, core3_50), (16, core3_51), (16, core3_52), (16, core3_53), (16, core3_54), (16, core3_55),
   (16, core3_56), (16, core3_57), (16, core3_58), (16, core3_59), (16, core3_60), (16, core3_61), (16, core3_62),
   (16, core3_63), (16, core3_64), (16, core3_65), (16, core3_66), (16, core3_67), (16, core3_68), (16, core3_69),
   (16, core3_70), (16, core3_71), (16, core3_72), (16, core3_73), (16, core3_74), (16, core3_75), (16, core3_76),
   (16, core3_77), (16, core3_78), (16, core3_79), (16, core3_80), (16, core3_81), (16, core3_82), (16, core3_83),
   (16, core3_84), (17, core3_85), (17, core3_86), (17, core3_87), (17, core3_88), (17, core3_89), (17, core3_90),
   (18, core3_91), (18, core3_92), (18, core3_93), (19, core3_94), (19, core3_95), (19, core3_96), (19, core3_97),
   (19, core3_98), (19, core3_99), (19, core3_100), (19, core3_101), (19, core3_102), (19, core3_103), (19, core3_104),
   (19, core3_105), (19, core3_106), (19, core3_107), (19, core3_108), (19, core3_109), (19, core3_110), (19, core3_111),
   (19, core3_112), (19, core3_113), (19, core3_114), (19, core3_115), (19, core3_116), (19, core3_117), (23, core3_118),
   (23, core3_119), (23, core3_120), (23, core3_121), (23, core3_122), (23, core3_123), (23, core3_124), (23, core3_125),
   (24, core3_126), (24, core3_127), (24, core3_128), (24, core3_129), (26, core3_130), (26, core3_131), (26, core3_132),
   (26, core3_133), (26, core3_134), (26, core3_135), (26, core3_136), (26, core3_137), (26, core3_138), (26, core3_139),
   (26, core3_140), (26, core3_141), (29, core3_142), (29, core3_143), (29, core3_144), (29, core3_145), (29, core3_146),
   (29, core3_147), (29, core3_148), (29, core3_149), (29, core3_150), (29, core3_151), (32, core3_152), (32, core3_153),
   (32, core3_154), (32, core3_155), (32, core3_156), (32, core3_157), (32, core3_158), (32, core3_159), (32, core3_160),
   (32, core3_161), (32, core3_162), (32, core3_163), (32, core3_164), (32, core3_165), (32, core3_166), (32, core3_167),
   (32, core3_168), (32, core3_169), (32, core3_170), (32, core3_171), (32, core3_172), (32, core3_173), (32, core3_174),
   (32, core3_175), (32, core3_176), (32, core3_177), (32, core3_178), (32, core3_179), (32, core3_180), (32, core3_181),
   (32, core3_182), (32, core3_183), (32, core3_184), (32, core3_185), (32, core3_186), (32, core3_187), (38, core3_188),
   (38, core3_189), (38, core3_190), (38, core3_191), (38, core3_192), (38, core3_193), (38, core3_194), (38, core3_195),
   (38, core3_196), (38, core3_197), (38, core3_198), (38, core3_199), (38, core3_200), (38, core3_201), (38, core3_202),
   (38, core3_203), (38, core3_204), (38, core3_205), (41, core3_206), (41, core3_207), (41, core3_208), (41, core3_209),
   (41, core3_210), (41, core3_211), (41, core3_212), (41, core3_213), (41, core3_214), (41, core3_215), (41, core3_216),
   (41, core3_217), (41, core3_218), (41, core3_219), (47, core3_220), (47, core3_221), (47, core3_222), (47, core3_223),
   (47, core3_224), (47, core3_225), (47, core3_226), (47, core3_227), (47, core3_228), (47, core3_229), (47, core3_230),
   (47, core3_231), (47, core3_232), (47, core3_233), (47, core3_234), (47, core3_235)]

theorem certs3_ok : certs3.all (fun r => coreOK (setting 71 200 r.1) start finish r.2) = true := by
  unfold certs3
  refine all_cons_ok core3_0_ok ?_
  refine all_cons_ok core3_1_ok ?_
  refine all_cons_ok core3_2_ok ?_
  refine all_cons_ok core3_3_ok ?_
  refine all_cons_ok core3_4_ok ?_
  refine all_cons_ok core3_5_ok ?_
  refine all_cons_ok core3_6_ok ?_
  refine all_cons_ok core3_7_ok ?_
  refine all_cons_ok core3_8_ok ?_
  refine all_cons_ok core3_9_ok ?_
  refine all_cons_ok core3_10_ok ?_
  refine all_cons_ok core3_11_ok ?_
  refine all_cons_ok core3_12_ok ?_
  refine all_cons_ok core3_13_ok ?_
  refine all_cons_ok core3_14_ok ?_
  refine all_cons_ok core3_15_ok ?_
  refine all_cons_ok core3_16_ok ?_
  refine all_cons_ok core3_17_ok ?_
  refine all_cons_ok core3_18_ok ?_
  refine all_cons_ok core3_19_ok ?_
  refine all_cons_ok core3_20_ok ?_
  refine all_cons_ok core3_21_ok ?_
  refine all_cons_ok core3_22_ok ?_
  refine all_cons_ok core3_23_ok ?_
  refine all_cons_ok core3_24_ok ?_
  refine all_cons_ok core3_25_ok ?_
  refine all_cons_ok core3_26_ok ?_
  refine all_cons_ok core3_27_ok ?_
  refine all_cons_ok core3_28_ok ?_
  refine all_cons_ok core3_29_ok ?_
  refine all_cons_ok core3_30_ok ?_
  refine all_cons_ok core3_31_ok ?_
  refine all_cons_ok core3_32_ok ?_
  refine all_cons_ok core3_33_ok ?_
  refine all_cons_ok core3_34_ok ?_
  refine all_cons_ok core3_35_ok ?_
  refine all_cons_ok core3_36_ok ?_
  refine all_cons_ok core3_37_ok ?_
  refine all_cons_ok core3_38_ok ?_
  refine all_cons_ok core3_39_ok ?_
  refine all_cons_ok core3_40_ok ?_
  refine all_cons_ok core3_41_ok ?_
  refine all_cons_ok core3_42_ok ?_
  refine all_cons_ok core3_43_ok ?_
  refine all_cons_ok core3_44_ok ?_
  refine all_cons_ok core3_45_ok ?_
  refine all_cons_ok core3_46_ok ?_
  refine all_cons_ok core3_47_ok ?_
  refine all_cons_ok core3_48_ok ?_
  refine all_cons_ok core3_49_ok ?_
  refine all_cons_ok core3_50_ok ?_
  refine all_cons_ok core3_51_ok ?_
  refine all_cons_ok core3_52_ok ?_
  refine all_cons_ok core3_53_ok ?_
  refine all_cons_ok core3_54_ok ?_
  refine all_cons_ok core3_55_ok ?_
  refine all_cons_ok core3_56_ok ?_
  refine all_cons_ok core3_57_ok ?_
  refine all_cons_ok core3_58_ok ?_
  refine all_cons_ok core3_59_ok ?_
  refine all_cons_ok core3_60_ok ?_
  refine all_cons_ok core3_61_ok ?_
  refine all_cons_ok core3_62_ok ?_
  refine all_cons_ok core3_63_ok ?_
  refine all_cons_ok core3_64_ok ?_
  refine all_cons_ok core3_65_ok ?_
  refine all_cons_ok core3_66_ok ?_
  refine all_cons_ok core3_67_ok ?_
  refine all_cons_ok core3_68_ok ?_
  refine all_cons_ok core3_69_ok ?_
  refine all_cons_ok core3_70_ok ?_
  refine all_cons_ok core3_71_ok ?_
  refine all_cons_ok core3_72_ok ?_
  refine all_cons_ok core3_73_ok ?_
  refine all_cons_ok core3_74_ok ?_
  refine all_cons_ok core3_75_ok ?_
  refine all_cons_ok core3_76_ok ?_
  refine all_cons_ok core3_77_ok ?_
  refine all_cons_ok core3_78_ok ?_
  refine all_cons_ok core3_79_ok ?_
  refine all_cons_ok core3_80_ok ?_
  refine all_cons_ok core3_81_ok ?_
  refine all_cons_ok core3_82_ok ?_
  refine all_cons_ok core3_83_ok ?_
  refine all_cons_ok core3_84_ok ?_
  refine all_cons_ok core3_85_ok ?_
  refine all_cons_ok core3_86_ok ?_
  refine all_cons_ok core3_87_ok ?_
  refine all_cons_ok core3_88_ok ?_
  refine all_cons_ok core3_89_ok ?_
  refine all_cons_ok core3_90_ok ?_
  refine all_cons_ok core3_91_ok ?_
  refine all_cons_ok core3_92_ok ?_
  refine all_cons_ok core3_93_ok ?_
  refine all_cons_ok core3_94_ok ?_
  refine all_cons_ok core3_95_ok ?_
  refine all_cons_ok core3_96_ok ?_
  refine all_cons_ok core3_97_ok ?_
  refine all_cons_ok core3_98_ok ?_
  refine all_cons_ok core3_99_ok ?_
  refine all_cons_ok core3_100_ok ?_
  refine all_cons_ok core3_101_ok ?_
  refine all_cons_ok core3_102_ok ?_
  refine all_cons_ok core3_103_ok ?_
  refine all_cons_ok core3_104_ok ?_
  refine all_cons_ok core3_105_ok ?_
  refine all_cons_ok core3_106_ok ?_
  refine all_cons_ok core3_107_ok ?_
  refine all_cons_ok core3_108_ok ?_
  refine all_cons_ok core3_109_ok ?_
  refine all_cons_ok core3_110_ok ?_
  refine all_cons_ok core3_111_ok ?_
  refine all_cons_ok core3_112_ok ?_
  refine all_cons_ok core3_113_ok ?_
  refine all_cons_ok core3_114_ok ?_
  refine all_cons_ok core3_115_ok ?_
  refine all_cons_ok core3_116_ok ?_
  refine all_cons_ok core3_117_ok ?_
  refine all_cons_ok core3_118_ok ?_
  refine all_cons_ok core3_119_ok ?_
  refine all_cons_ok core3_120_ok ?_
  refine all_cons_ok core3_121_ok ?_
  refine all_cons_ok core3_122_ok ?_
  refine all_cons_ok core3_123_ok ?_
  refine all_cons_ok core3_124_ok ?_
  refine all_cons_ok core3_125_ok ?_
  refine all_cons_ok core3_126_ok ?_
  refine all_cons_ok core3_127_ok ?_
  refine all_cons_ok core3_128_ok ?_
  refine all_cons_ok core3_129_ok ?_
  refine all_cons_ok core3_130_ok ?_
  refine all_cons_ok core3_131_ok ?_
  refine all_cons_ok core3_132_ok ?_
  refine all_cons_ok core3_133_ok ?_
  refine all_cons_ok core3_134_ok ?_
  refine all_cons_ok core3_135_ok ?_
  refine all_cons_ok core3_136_ok ?_
  refine all_cons_ok core3_137_ok ?_
  refine all_cons_ok core3_138_ok ?_
  refine all_cons_ok core3_139_ok ?_
  refine all_cons_ok core3_140_ok ?_
  refine all_cons_ok core3_141_ok ?_
  refine all_cons_ok core3_142_ok ?_
  refine all_cons_ok core3_143_ok ?_
  refine all_cons_ok core3_144_ok ?_
  refine all_cons_ok core3_145_ok ?_
  refine all_cons_ok core3_146_ok ?_
  refine all_cons_ok core3_147_ok ?_
  refine all_cons_ok core3_148_ok ?_
  refine all_cons_ok core3_149_ok ?_
  refine all_cons_ok core3_150_ok ?_
  refine all_cons_ok core3_151_ok ?_
  refine all_cons_ok core3_152_ok ?_
  refine all_cons_ok core3_153_ok ?_
  refine all_cons_ok core3_154_ok ?_
  refine all_cons_ok core3_155_ok ?_
  refine all_cons_ok core3_156_ok ?_
  refine all_cons_ok core3_157_ok ?_
  refine all_cons_ok core3_158_ok ?_
  refine all_cons_ok core3_159_ok ?_
  refine all_cons_ok core3_160_ok ?_
  refine all_cons_ok core3_161_ok ?_
  refine all_cons_ok core3_162_ok ?_
  refine all_cons_ok core3_163_ok ?_
  refine all_cons_ok core3_164_ok ?_
  refine all_cons_ok core3_165_ok ?_
  refine all_cons_ok core3_166_ok ?_
  refine all_cons_ok core3_167_ok ?_
  refine all_cons_ok core3_168_ok ?_
  refine all_cons_ok core3_169_ok ?_
  refine all_cons_ok core3_170_ok ?_
  refine all_cons_ok core3_171_ok ?_
  refine all_cons_ok core3_172_ok ?_
  refine all_cons_ok core3_173_ok ?_
  refine all_cons_ok core3_174_ok ?_
  refine all_cons_ok core3_175_ok ?_
  refine all_cons_ok core3_176_ok ?_
  refine all_cons_ok core3_177_ok ?_
  refine all_cons_ok core3_178_ok ?_
  refine all_cons_ok core3_179_ok ?_
  refine all_cons_ok core3_180_ok ?_
  refine all_cons_ok core3_181_ok ?_
  refine all_cons_ok core3_182_ok ?_
  refine all_cons_ok core3_183_ok ?_
  refine all_cons_ok core3_184_ok ?_
  refine all_cons_ok core3_185_ok ?_
  refine all_cons_ok core3_186_ok ?_
  refine all_cons_ok core3_187_ok ?_
  refine all_cons_ok core3_188_ok ?_
  refine all_cons_ok core3_189_ok ?_
  refine all_cons_ok core3_190_ok ?_
  refine all_cons_ok core3_191_ok ?_
  refine all_cons_ok core3_192_ok ?_
  refine all_cons_ok core3_193_ok ?_
  refine all_cons_ok core3_194_ok ?_
  refine all_cons_ok core3_195_ok ?_
  refine all_cons_ok core3_196_ok ?_
  refine all_cons_ok core3_197_ok ?_
  refine all_cons_ok core3_198_ok ?_
  refine all_cons_ok core3_199_ok ?_
  refine all_cons_ok core3_200_ok ?_
  refine all_cons_ok core3_201_ok ?_
  refine all_cons_ok core3_202_ok ?_
  refine all_cons_ok core3_203_ok ?_
  refine all_cons_ok core3_204_ok ?_
  refine all_cons_ok core3_205_ok ?_
  refine all_cons_ok core3_206_ok ?_
  refine all_cons_ok core3_207_ok ?_
  refine all_cons_ok core3_208_ok ?_
  refine all_cons_ok core3_209_ok ?_
  refine all_cons_ok core3_210_ok ?_
  refine all_cons_ok core3_211_ok ?_
  refine all_cons_ok core3_212_ok ?_
  refine all_cons_ok core3_213_ok ?_
  refine all_cons_ok core3_214_ok ?_
  refine all_cons_ok core3_215_ok ?_
  refine all_cons_ok core3_216_ok ?_
  refine all_cons_ok core3_217_ok ?_
  refine all_cons_ok core3_218_ok ?_
  refine all_cons_ok core3_219_ok ?_
  refine all_cons_ok core3_220_ok ?_
  refine all_cons_ok core3_221_ok ?_
  refine all_cons_ok core3_222_ok ?_
  refine all_cons_ok core3_223_ok ?_
  refine all_cons_ok core3_224_ok ?_
  refine all_cons_ok core3_225_ok ?_
  refine all_cons_ok core3_226_ok ?_
  refine all_cons_ok core3_227_ok ?_
  refine all_cons_ok core3_228_ok ?_
  refine all_cons_ok core3_229_ok ?_
  refine all_cons_ok core3_230_ok ?_
  refine all_cons_ok core3_231_ok ?_
  refine all_cons_ok core3_232_ok ?_
  refine all_cons_ok core3_233_ok ?_
  refine all_cons_ok core3_234_ok ?_
  refine all_cons_ok core3_235_ok ?_
  rfl

end Erdos361.Certificates.Row26Left.RatedWidths
