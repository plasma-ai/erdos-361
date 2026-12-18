module

public import Erdos361.Certificates.Row26Left.RatedSettings

/-! # Width certificates at rate 179/500 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths

def core1_0 : CoreCert :=
  ⟨1, [0, 2, 3, 4], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_0_ok : coreOK (setting 179 500 13) start finish core1_0 = true := by
  apply direct_ok <;> decide +kernel

def core1_1 : CoreCert :=
  ⟨1, [0, 2, 3, 5], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_1_ok : coreOK (setting 179 500 13) start finish core1_1 = true := by
  apply direct_ok <;> decide +kernel

def core1_2 : CoreCert :=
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

private theorem core1_2_ok : coreOK (setting 179 500 13) start finish core1_2 = true := by decide +kernel

def core1_3 : CoreCert :=
  ⟨1, [0, 2, 5, 8], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (3, .packing (some (2, 1))), (5, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core1_3_ok : coreOK (setting 179 500 13) start finish core1_3 = true := by
  apply direct_ok <;> decide +kernel

def core1_4 : CoreCert :=
  ⟨1, [0, 3, 5, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_4_ok : coreOK (setting 179 500 13) start finish core1_4 = true := by
  apply direct_ok <;> decide +kernel

def core1_5 : CoreCert :=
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

private theorem core1_5_ok : coreOK (setting 179 500 13) start finish core1_5 = true := by decide +kernel

def core1_6 : CoreCert :=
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

private theorem core1_6_ok : coreOK (setting 179 500 13) start finish core1_6 = true := by decide +kernel

def core1_7 : CoreCert :=
  ⟨1, [0, 5, 6, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_7_ok : coreOK (setting 179 500 13) start finish core1_7 = true := by
  apply direct_ok <;> decide +kernel

def core1_8 : CoreCert :=
  ⟨1, [0, 5, 6, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .symmetric 11 (some (8, 1))), (7, .packing (some (2, 1))), (11, .packing (some (2, 1))), (12, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core1_8_ok : coreOK (setting 179 500 13) start finish core1_8 = true := by
  apply direct_ok <;> decide +kernel

def core1_9 : CoreCert :=
  ⟨1, [0, 5, 8, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (8, .symmetric 5 (some (4, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_9_ok : coreOK (setting 179 500 13) start finish core1_9 = true := by
  apply direct_ok <;> decide +kernel

def core1_10 : CoreCert :=
  ⟨1, [0, 5, 8, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (8, .packing (some (2, 2))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_10_ok : coreOK (setting 179 500 13) start finish core1_10 = true := by
  apply direct_ok <;> decide +kernel

def core1_11 : CoreCert :=
  ⟨1, [0, 6, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (5, 1))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_11_ok : coreOK (setting 179 500 13) start finish core1_11 = true := by
  apply direct_ok <;> decide +kernel

def core1_12 : CoreCert :=
  ⟨1, [0, 6, 11, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 2))), (7, .packing (some (2, 1))), (11, .packing (some (2, 2))), (12, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_12_ok : coreOK (setting 179 500 13) start finish core1_12 = true := by
  apply direct_ok <;> decide +kernel

def core1_13 : CoreCert :=
  ⟨1, [0, 8, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_13_ok : coreOK (setting 179 500 13) start finish core1_13 = true := by
  apply direct_ok <;> decide +kernel

def core1_14 : CoreCert :=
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

private theorem core1_14_ok : coreOK (setting 179 500 13) start finish core1_14 = true := by decide +kernel

def core1_15 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .symmetric 6 (some (5, 1))), (7, .packing (some (2, 1))), (11, .symmetric 12 (some (9, 1))), (12, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_15_ok : coreOK (setting 179 500 16) start finish core1_15 = true := by
  apply direct_ok <;> decide +kernel

def core1_16 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_16_ok : coreOK (setting 179 500 16) start finish core1_16 = true := by
  apply direct_ok <;> decide +kernel

def core1_17 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_17_ok : coreOK (setting 179 500 16) start finish core1_17 = true := by
  apply direct_ok <;> decide +kernel

def core1_18 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_18_ok : coreOK (setting 179 500 16) start finish core1_18 = true := by
  apply direct_ok <;> decide +kernel

def core1_19 : CoreCert :=
  ⟨4, [0, 1, 5, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_19_ok : coreOK (setting 179 500 16) start finish core1_19 = true := by
  apply direct_ok <;> decide +kernel

def core1_20 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (4, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_20_ok : coreOK (setting 179 500 16) start finish core1_20 = true := by
  apply direct_ok <;> decide +kernel

def core1_21 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (2, 2))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_21_ok : coreOK (setting 179 500 16) start finish core1_21 = true := by
  apply direct_ok <;> decide +kernel

def core1_22 : CoreCert :=
  ⟨4, [0, 1, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_22_ok : coreOK (setting 179 500 16) start finish core1_22 = true := by
  apply direct_ok <;> decide +kernel

def core1_23 : CoreCert :=
  ⟨4, [0, 1, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_23_ok : coreOK (setting 179 500 16) start finish core1_23 = true := by
  apply direct_ok <;> decide +kernel

def core1_24 : CoreCert :=
  ⟨4, [0, 1, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core1_24_ok : coreOK (setting 179 500 16) start finish core1_24 = true := by
  apply direct_ok <;> decide +kernel

def core1_25 : CoreCert :=
  ⟨4, [0, 1, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_25_ok : coreOK (setting 179 500 16) start finish core1_25 = true := by
  apply direct_ok <;> decide +kernel

def core1_26 : CoreCert :=
  ⟨4, [0, 1, 9, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_26_ok : coreOK (setting 179 500 16) start finish core1_26 = true := by
  apply direct_ok <;> decide +kernel

def core1_27 : CoreCert :=
  ⟨4, [0, 1, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_27_ok : coreOK (setting 179 500 16) start finish core1_27 = true := by
  apply direct_ok <;> decide +kernel

def core1_28 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .symmetric 6 (some (5, 1))), (15, .symmetric 12 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core1_28_ok : coreOK (setting 179 500 16) start finish core1_28 = true := by
  apply direct_ok <;> decide +kernel

def core1_29 : CoreCert :=
  ⟨4, [0, 3, 5, 6, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_29_ok : coreOK (setting 179 500 16) start finish core1_29 = true := by
  apply direct_ok <;> decide +kernel

def core1_30 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_30_ok : coreOK (setting 179 500 16) start finish core1_30 = true := by
  apply direct_ok <;> decide +kernel

def core1_31 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_31_ok : coreOK (setting 179 500 16) start finish core1_31 = true := by
  apply direct_ok <;> decide +kernel

def core1_32 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_32_ok : coreOK (setting 179 500 16) start finish core1_32 = true := by
  apply direct_ok <;> decide +kernel

def core1_33 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_33_ok : coreOK (setting 179 500 16) start finish core1_33 = true := by
  apply direct_ok <;> decide +kernel

def core1_34 : CoreCert :=
  ⟨4, [0, 3, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_34_ok : coreOK (setting 179 500 16) start finish core1_34 = true := by
  apply direct_ok <;> decide +kernel

def core1_35 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 12 (some (9, 1))), (6, .symmetric 6 (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_35_ok : coreOK (setting 179 500 16) start finish core1_35 = true := by
  apply direct_ok <;> decide +kernel

def core1_36 : CoreCert :=
  ⟨4, [0, 3, 7, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_36_ok : coreOK (setting 179 500 16) start finish core1_36 = true := by
  apply direct_ok <;> decide +kernel

def core1_37 : CoreCert :=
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

private theorem core1_37_ok : coreOK (setting 179 500 16) start finish core1_37 = true := by decide +kernel

def core1_38 : CoreCert :=
  ⟨4, [0, 3, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (2, 2))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_38_ok : coreOK (setting 179 500 16) start finish core1_38 = true := by
  apply direct_ok <;> decide +kernel

def core1_39 : CoreCert :=
  ⟨4, [0, 3, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_39_ok : coreOK (setting 179 500 16) start finish core1_39 = true := by
  apply direct_ok <;> decide +kernel

def core1_40 : CoreCert :=
  ⟨4, [0, 3, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_40_ok : coreOK (setting 179 500 16) start finish core1_40 = true := by
  apply direct_ok <;> decide +kernel

def core1_41 : CoreCert :=
  ⟨4, [0, 5, 6, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (5, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_41_ok : coreOK (setting 179 500 16) start finish core1_41 = true := by
  apply direct_ok <;> decide +kernel

def core1_42 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 12 (some (9, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (14, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_42_ok : coreOK (setting 179 500 16) start finish core1_42 = true := by
  apply direct_ok <;> decide +kernel

def core1_43 : CoreCert :=
  ⟨4, [0, 5, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (4, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_43_ok : coreOK (setting 179 500 16) start finish core1_43 = true := by
  apply direct_ok <;> decide +kernel

def core1_44 : CoreCert :=
  ⟨4, [0, 7, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_44_ok : coreOK (setting 179 500 16) start finish core1_44 = true := by
  apply direct_ok <;> decide +kernel

def core1_45 : CoreCert :=
  ⟨8, [0, 1, 2, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (9, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_45_ok : coreOK (setting 179 500 16) start finish core1_45 = true := by
  apply direct_ok <;> decide +kernel

def core1_46 : CoreCert :=
  ⟨8, [0, 1, 2, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (1, 3))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_46_ok : coreOK (setting 179 500 16) start finish core1_46 = true := by
  apply direct_ok <;> decide +kernel

def core1_47 : CoreCert :=
  ⟨8, [0, 1, 2, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core1_47_ok : coreOK (setting 179 500 16) start finish core1_47 = true := by
  apply direct_ok <;> decide +kernel

def core1_48 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_48_ok : coreOK (setting 179 500 16) start finish core1_48 = true := by
  apply direct_ok <;> decide +kernel

def core1_49 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_49_ok : coreOK (setting 179 500 16) start finish core1_49 = true := by
  apply direct_ok <;> decide +kernel

def core1_50 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_50_ok : coreOK (setting 179 500 16) start finish core1_50 = true := by
  apply direct_ok <;> decide +kernel

def core1_51 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_51_ok : coreOK (setting 179 500 16) start finish core1_51 = true := by
  apply direct_ok <;> decide +kernel

def core1_52 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_52_ok : coreOK (setting 179 500 16) start finish core1_52 = true := by
  apply direct_ok <;> decide +kernel

def core1_53 : CoreCert :=
  ⟨8, [0, 1, 3, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_53_ok : coreOK (setting 179 500 16) start finish core1_53 = true := by
  apply direct_ok <;> decide +kernel

def core1_54 : CoreCert :=
  ⟨8, [0, 1, 3, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_54_ok : coreOK (setting 179 500 16) start finish core1_54 = true := by
  apply direct_ok <;> decide +kernel

def core1_55 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_55_ok : coreOK (setting 179 500 16) start finish core1_55 = true := by
  apply direct_ok <;> decide +kernel

def core1_56 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .packing (some (2, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .packing (some (2, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_56_ok : coreOK (setting 179 500 16) start finish core1_56 = true := by
  apply direct_ok <;> decide +kernel

def core1_57 : CoreCert :=
  ⟨8, [0, 1, 5, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .symmetric 8 (some (1, 3))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_57_ok : coreOK (setting 179 500 16) start finish core1_57 = true := by
  apply direct_ok <;> decide +kernel

def core1_58 : CoreCert :=
  ⟨8, [0, 1, 5, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_58_ok : coreOK (setting 179 500 16) start finish core1_58 = true := by
  apply direct_ok <;> decide +kernel

def core1_59 : CoreCert :=
  ⟨8, [0, 1, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_59_ok : coreOK (setting 179 500 16) start finish core1_59 = true := by
  apply direct_ok <;> decide +kernel

def core1_60 : CoreCert :=
  ⟨8, [0, 1, 9, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_60_ok : coreOK (setting 179 500 16) start finish core1_60 = true := by
  apply direct_ok <;> decide +kernel

def core1_61 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 8 (some (1, 3))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_61_ok : coreOK (setting 179 500 16) start finish core1_61 = true := by
  apply direct_ok <;> decide +kernel

def core1_62 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_62_ok : coreOK (setting 179 500 16) start finish core1_62 = true := by
  apply direct_ok <;> decide +kernel

def core1_63 : CoreCert :=
  ⟨8, [0, 2, 5, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (7, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_63_ok : coreOK (setting 179 500 16) start finish core1_63 = true := by
  apply direct_ok <;> decide +kernel

def core1_64 : CoreCert :=
  ⟨8, [0, 2, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_64_ok : coreOK (setting 179 500 16) start finish core1_64 = true := by
  apply direct_ok <;> decide +kernel

def core1_65 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 1))), (7, .symmetric 8 (some (6, 1))), (9, .symmetric 8 (some (6, 1))), (11, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_65_ok : coreOK (setting 179 500 16) start finish core1_65 = true := by
  apply direct_ok <;> decide +kernel

def core1_66 : CoreCert :=
  ⟨8, [0, 3, 6, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (1, 3))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (2, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_66_ok : coreOK (setting 179 500 16) start finish core1_66 = true := by
  apply direct_ok <;> decide +kernel

def core1_67 : CoreCert :=
  ⟨8, [0, 3, 6, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 1))), (9, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core1_67_ok : coreOK (setting 179 500 16) start finish core1_67 = true := by
  apply direct_ok <;> decide +kernel

def core1_68 : CoreCert :=
  ⟨8, [0, 3, 6, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (9, .packing (some (2, 1))), (11, .symmetric 8 (some (6, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_68_ok : coreOK (setting 179 500 16) start finish core1_68 = true := by
  apply direct_ok <;> decide +kernel

def core1_69 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_69_ok : coreOK (setting 179 500 16) start finish core1_69 = true := by
  apply direct_ok <;> decide +kernel

def core1_70 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_70_ok : coreOK (setting 179 500 16) start finish core1_70 = true := by
  apply direct_ok <;> decide +kernel

def core1_71 : CoreCert :=
  ⟨8, [0, 3, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .packing (some (2, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_71_ok : coreOK (setting 179 500 16) start finish core1_71 = true := by
  apply direct_ok <;> decide +kernel

def core1_72 : CoreCert :=
  ⟨8, [0, 3, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_72_ok : coreOK (setting 179 500 16) start finish core1_72 = true := by
  apply direct_ok <;> decide +kernel

def core1_73 : CoreCert :=
  ⟨8, [0, 3, 9, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (2, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_73_ok : coreOK (setting 179 500 16) start finish core1_73 = true := by
  apply direct_ok <;> decide +kernel

def core1_74 : CoreCert :=
  ⟨8, [0, 3, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_74_ok : coreOK (setting 179 500 16) start finish core1_74 = true := by
  apply direct_ok <;> decide +kernel

def core1_75 : CoreCert :=
  ⟨8, [0, 5, 6, 7, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_75_ok : coreOK (setting 179 500 16) start finish core1_75 = true := by
  apply direct_ok <;> decide +kernel

def core1_76 : CoreCert :=
  ⟨8, [0, 5, 6, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_76_ok : coreOK (setting 179 500 16) start finish core1_76 = true := by
  apply direct_ok <;> decide +kernel

def core1_77 : CoreCert :=
  ⟨8, [0, 5, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (1, 3))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_77_ok : coreOK (setting 179 500 16) start finish core1_77 = true := by
  apply direct_ok <;> decide +kernel

def core1_78 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_78_ok : coreOK (setting 179 500 16) start finish core1_78 = true := by
  apply direct_ok <;> decide +kernel

def core1_79 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_79_ok : coreOK (setting 179 500 16) start finish core1_79 = true := by
  apply direct_ok <;> decide +kernel

def core1_80 : CoreCert :=
  ⟨8, [0, 5, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_80_ok : coreOK (setting 179 500 16) start finish core1_80 = true := by
  apply direct_ok <;> decide +kernel

def core1_81 : CoreCert :=
  ⟨8, [0, 5, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_81_ok : coreOK (setting 179 500 16) start finish core1_81 = true := by
  apply direct_ok <;> decide +kernel

def core1_82 : CoreCert :=
  ⟨8, [0, 6, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_82_ok : coreOK (setting 179 500 16) start finish core1_82 = true := by
  apply direct_ok <;> decide +kernel

def core1_83 : CoreCert :=
  ⟨8, [0, 6, 7, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (6, .symmetric 4 (some (3, 1))), (7, .symmetric 8 (some (6, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core1_83_ok : coreOK (setting 179 500 16) start finish core1_83 = true := by
  apply direct_ok <;> decide +kernel

def core1_84 : CoreCert :=
  ⟨8, [0, 7, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (7, .symmetric 8 (some (1, 3))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_84_ok : coreOK (setting 179 500 16) start finish core1_84 = true := by
  apply direct_ok <;> decide +kernel

def core1_85 : CoreCert :=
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

private theorem core1_85_ok : coreOK (setting 179 500 17) start finish core1_85 = true := by decide +kernel

def core1_86 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (5, 1))), (16, .symmetric 13 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core1_86_ok : coreOK (setting 179 500 17) start finish core1_86 = true := by
  apply direct_ok <;> decide +kernel

def core1_87 : CoreCert :=
  ⟨7, [0, 1, 2, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1))), (16, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core1_87_ok : coreOK (setting 179 500 17) start finish core1_87 = true := by
  apply direct_ok <;> decide +kernel

def core1_88 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_88_ok : coreOK (setting 179 500 17) start finish core1_88 = true := by
  apply direct_ok <;> decide +kernel

def core1_89 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (9, 1))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_89_ok : coreOK (setting 179 500 17) start finish core1_89 = true := by
  apply direct_ok <;> decide +kernel

def core1_90 : CoreCert :=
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

private theorem core1_90_ok : coreOK (setting 179 500 17) start finish core1_90 = true := by decide +kernel

def core1_91 : CoreCert :=
  ⟨6, [0, 1, 9, 10, 11, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (1, 3))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_91_ok : coreOK (setting 179 500 18) start finish core1_91 = true := by
  apply direct_ok <;> decide +kernel

def core1_92 : CoreCert :=
  ⟨6, [0, 4, 5, 9, 13, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (9, .packing (some (1, 3))), (13, .packing (some (2, 2))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_92_ok : coreOK (setting 179 500 18) start finish core1_92 = true := by
  apply direct_ok <;> decide +kernel

def core1_93 : CoreCert :=
  ⟨6, [0, 5, 7, 9, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_93_ok : coreOK (setting 179 500 18) start finish core1_93 = true := by
  apply direct_ok <;> decide +kernel

def core1_94 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 6], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_94_ok : coreOK (setting 179 500 19) start finish core1_94 = true := by
  apply direct_ok <;> decide +kernel

def core1_95 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_95_ok : coreOK (setting 179 500 19) start finish core1_95 = true := by
  apply direct_ok <;> decide +kernel

def core1_96 : CoreCert :=
  ⟨1, [0, 2, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (11, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_96_ok : coreOK (setting 179 500 19) start finish core1_96 = true := by
  apply direct_ok <;> decide +kernel

def core1_97 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_97_ok : coreOK (setting 179 500 19) start finish core1_97 = true := by
  apply direct_ok <;> decide +kernel

def core1_98 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 15, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (4, 1))), (17, .symmetric 9 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core1_98_ok : coreOK (setting 179 500 19) start finish core1_98 = true := by
  apply direct_ok <;> decide +kernel

def core1_99 : CoreCert :=
  ⟨1, [0, 2, 5, 7, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 11 (some (8, 1))), (9, .packing (some (2, 1))), (12, .symmetric 8 (some (6, 1))), (14, .packing (some (4, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_99_ok : coreOK (setting 179 500 19) start finish core1_99 = true := by
  apply direct_ok <;> decide +kernel

def core1_100 : CoreCert :=
  ⟨1, [0, 2, 7, 8, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (8, .packing (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_100_ok : coreOK (setting 179 500 19) start finish core1_100 = true := by
  apply direct_ok <;> decide +kernel

def core1_101 : CoreCert :=
  ⟨1, [0, 2, 7, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (2, 1))), (12, .packing (some (2, 2))), (14, .packing (some (4, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_101_ok : coreOK (setting 179 500 19) start finish core1_101 = true := by
  apply direct_ok <;> decide +kernel

def core1_102 : CoreCert :=
  ⟨1, [0, 3, 4, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 5 (some (4, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 1))), (11, .symmetric 7 (some (5, 1))), (15, .symmetric 14 (some (10, 1))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_102_ok : coreOK (setting 179 500 19) start finish core1_102 = true := by
  apply direct_ok <;> decide +kernel

def core1_103 : CoreCert :=
  ⟨1, [0, 3, 5, 8, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .symmetric 12 (some (9, 1))), (11, .symmetric 7 (some (5, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_103_ok : coreOK (setting 179 500 19) start finish core1_103 = true := by
  apply direct_ok <;> decide +kernel

def core1_104 : CoreCert :=
  ⟨1, [0, 3, 6, 9, 12, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))), (9, .packing (some (3, 1))), (10, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_104_ok : coreOK (setting 179 500 19) start finish core1_104 = true := by
  apply direct_ok <;> decide +kernel

def core1_105 : CoreCert :=
  ⟨1, [0, 3, 7, 8, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (11, .symmetric 7 (some (5, 1))), (15, .packing (some (1, 3))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_105_ok : coreOK (setting 179 500 19) start finish core1_105 = true := by
  apply direct_ok <;> decide +kernel

def core1_106 : CoreCert :=
  ⟨1, [0, 4, 5, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 1))), (9, .packing (some (6, 1))), (13, .packing (some (3, 1))), (14, .symmetric 15 (some (11, 1))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_106_ok : coreOK (setting 179 500 19) start finish core1_106 = true := by
  apply direct_ok <;> decide +kernel

def core1_107 : CoreCert :=
  ⟨1, [0, 4, 7, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (7, .packing (some (3, 1))), (8, .packing (some (2, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_107_ok : coreOK (setting 179 500 19) start finish core1_107 = true := by
  apply direct_ok <;> decide +kernel

def core1_108 : CoreCert :=
  ⟨1, [0, 5, 6, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (1, 3))), (7, .packing (some (2, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (3, 1))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_108_ok : coreOK (setting 179 500 19) start finish core1_108 = true := by
  apply direct_ok <;> decide +kernel

def core1_109 : CoreCert :=
  ⟨1, [0, 5, 7, 9, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .symmetric 8 (some (1, 3))), (14, .packing (some (5, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core1_109_ok : coreOK (setting 179 500 19) start finish core1_109 = true := by
  apply direct_ok <;> decide +kernel

def core1_110 : CoreCert :=
  ⟨1, [0, 5, 7, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_110_ok : coreOK (setting 179 500 19) start finish core1_110 = true := by
  apply direct_ok <;> decide +kernel

def core1_111 : CoreCert :=
  ⟨1, [0, 5, 8, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (9, .packing (some (1, 3))), (14, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_111_ok : coreOK (setting 179 500 19) start finish core1_111 = true := by
  apply direct_ok <;> decide +kernel

def core1_112 : CoreCert :=
  ⟨1, [0, 7, 8, 9, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (4, 1))), (9, .packing (some (2, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 1))), (17, .packing (some (3, 1))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_112_ok : coreOK (setting 179 500 19) start finish core1_112 = true := by
  apply direct_ok <;> decide +kernel

def core1_113 : CoreCert :=
  ⟨1, [0, 7, 8, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_113_ok : coreOK (setting 179 500 19) start finish core1_113 = true := by
  apply direct_ok <;> decide +kernel

def core1_114 : CoreCert :=
  ⟨1, [0, 7, 9, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .packing (some (2, 2))), (14, .packing (some (5, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_114_ok : coreOK (setting 179 500 19) start finish core1_114 = true := by
  apply direct_ok <;> decide +kernel

def core1_115 : CoreCert :=
  ⟨1, [0, 8, 9, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_115_ok : coreOK (setting 179 500 19) start finish core1_115 = true := by
  apply direct_ok <;> decide +kernel

def core1_116 : CoreCert :=
  ⟨1, [0, 12, 14, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (2, 2))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_116_ok : coreOK (setting 179 500 19) start finish core1_116 = true := by
  apply direct_ok <;> decide +kernel

def core1_117 : CoreCert :=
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

private theorem core1_117_ok : coreOK (setting 179 500 19) start finish core1_117 = true := by decide +kernel

def core1_118 : CoreCert :=
  ⟨1, [0, 16, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], (some ⟨[16, 16, 19], false, 1⟩), 2, true⟩]]⟩

private theorem core1_118_ok : coreOK (setting 179 500 23) start finish core1_118 = true := by decide +kernel

def core1_119 : CoreCert :=
  ⟨4, [0, 1, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_119_ok : coreOK (setting 179 500 23) start finish core1_119 = true := by
  apply direct_ok <;> decide +kernel

def core1_120 : CoreCert :=
  ⟨7, [0, 1, 2, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (20, .packing (some (4, 1))), (21, .symmetric 8 (some (6, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_120_ok : coreOK (setting 179 500 23) start finish core1_120 = true := by
  apply direct_ok <;> decide +kernel

def core1_121 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .packing (some (5, 1))), (22, .symmetric 13 (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_121_ok : coreOK (setting 179 500 23) start finish core1_121 = true := by
  apply direct_ok <;> decide +kernel

def core1_122 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .symmetric 5 (some (4, 1))), (22, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core1_122_ok : coreOK (setting 179 500 23) start finish core1_122 = true := by
  apply direct_ok <;> decide +kernel

def core1_123 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_123_ok : coreOK (setting 179 500 23) start finish core1_123 = true := by
  apply direct_ok <;> decide +kernel

def core1_124 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_124_ok : coreOK (setting 179 500 23) start finish core1_124 = true := by
  apply direct_ok <;> decide +kernel

def core1_125 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (7, .packing (some (3, 1)))], none, 1, true⟩],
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
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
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
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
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
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], none, 1, true⟩],
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 11 (some (8, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1)))], (some ⟨[1, 7, 7], false, 1⟩), 1, true⟩]]⟩

private theorem core1_125_ok : coreOK (setting 179 500 23) start finish core1_125 = true := by decide +kernel

def core1_126 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_126_ok : coreOK (setting 179 500 24) start finish core1_126 = true := by
  apply direct_ok <;> decide +kernel

def core1_127 : CoreCert :=
  ⟨12, [0, 2, 7, 9, 14, 16, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (16, .packing (some (2, 2))), (19, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_127_ok : coreOK (setting 179 500 24) start finish core1_127 = true := by
  apply direct_ok <;> decide +kernel

def core1_128 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 15, 17, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (8, .packing (some (2, 2))), (10, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (17, .packing (some (1, 3))), (22, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_128_ok : coreOK (setting 179 500 24) start finish core1_128 = true := by
  apply direct_ok <;> decide +kernel

def core1_129 : CoreCert :=
  ⟨12, [0, 8, 9, 10, 11, 21, 22, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (11, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 2))), (23, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_129_ok : coreOK (setting 179 500 24) start finish core1_129 = true := by
  apply direct_ok <;> decide +kernel

def core1_130 : CoreCert :=
  ⟨2, [0, 3, 5, 7, 10, 12, 17, 19, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (5, 1))), (7, .symmetric 4 (some (3, 1))), (10, .packing (some (3, 1))), (12, .packing (some (4, 2))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (24, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_130_ok : coreOK (setting 179 500 26) start finish core1_130 = true := by
  apply direct_ok <;> decide +kernel

def core1_131 : CoreCert :=
  ⟨4, [0, 1, 11, 12, 13, 14, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (1, 3))), (14, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (2, 2))), (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core1_131_ok : coreOK (setting 179 500 26) start finish core1_131 = true := by
  apply direct_ok <;> decide +kernel

def core1_132 : CoreCert :=
  ⟨6, [0, 1, 11, 12, 13, 14, 15, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .symmetric 7 (some (5, 1))), (13, .packing (some (1, 3))), (14, .packing (some (2, 2))), (15, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_132_ok : coreOK (setting 179 500 26) start finish core1_132 = true := by
  apply direct_ok <;> decide +kernel

def core1_133 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9, 12, 14, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (12, .symmetric 5 (some (2, 2))), (14, .packing (some (3, 2))), (19, .symmetric 10 (some (4, 2))), (21, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_133_ok : coreOK (setting 179 500 26) start finish core1_133 = true := by
  apply direct_ok <;> decide +kernel

def core1_134 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 13, 14, 15, 16, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 (some (4, 2))), (15, .packing (some (2, 2))), (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_134_ok : coreOK (setting 179 500 26) start finish core1_134 = true := by
  apply direct_ok <;> decide +kernel

def core1_135 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (4, 2))), (15, .packing (some (2, 2))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_135_ok : coreOK (setting 179 500 26) start finish core1_135 = true := by
  apply direct_ok <;> decide +kernel

def core1_136 : CoreCert :=
  ⟨14, [0, 9, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (4, 2))), (13, .packing (some (1, 3))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (2, 2))), (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core1_136_ok : coreOK (setting 179 500 26) start finish core1_136 = true := by
  apply direct_ok <;> decide +kernel

def core1_137 : CoreCert :=
  ⟨16, [0, 1, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 (some (4, 2))), (13, .packing (some (1, 3))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core1_137_ok : coreOK (setting 179 500 26) start finish core1_137 = true := by
  apply direct_ok <;> decide +kernel

def core1_138 : CoreCert :=
  ⟨18, [0, 5, 7, 12, 14, 17, 19, 21, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .symmetric 10 (some (4, 2))), (12, .packing (some (3, 2))), (14, .symmetric 5 (some (2, 2))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (21, .packing (some (3, 1))), (24, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_138_ok : coreOK (setting 179 500 26) start finish core1_138 = true := by
  apply direct_ok <;> decide +kernel

def core1_139 : CoreCert :=
  ⟨20, [0, 1, 2, 11, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 2))), (13, .packing (some (1, 3))), (14, .symmetric 7 (some (5, 1))), (15, .packing (some (3, 1))), (25, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_139_ok : coreOK (setting 179 500 26) start finish core1_139 = true := by
  apply direct_ok <;> decide +kernel

def core1_140 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (3, 2))), (15, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_140_ok : coreOK (setting 179 500 26) start finish core1_140 = true := by
  apply direct_ok <;> decide +kernel

def core1_141 : CoreCert :=
  ⟨24, [0, 2, 7, 9, 14, 16, 19, 21, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (14, .packing (some (4, 2))), (16, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (21, .packing (some (5, 1))), (23, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_141_ok : coreOK (setting 179 500 26) start finish core1_141 = true := by
  apply direct_ok <;> decide +kernel

def core1_142 : CoreCert :=
  ⟨1, [0, 20, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 (some (3, 2))), (26, .packing (some (4, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_142_ok : coreOK (setting 179 500 29) start finish core1_142 = true := by
  apply direct_ok <;> decide +kernel

def core1_143 : CoreCert :=
  ⟨4, [0, 1, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .packing (some (3, 2))), (26, .packing (some (3, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_143_ok : coreOK (setting 179 500 29) start finish core1_143 = true := by
  apply direct_ok <;> decide +kernel

def core1_144 : CoreCert :=
  ⟨7, [0, 1, 2, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (3, 2))), (2, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_144_ok : coreOK (setting 179 500 29) start finish core1_144 = true := by
  apply direct_ok <;> decide +kernel

def core1_145 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_145_ok : coreOK (setting 179 500 29) start finish core1_145 = true := by
  apply direct_ok <;> decide +kernel

def core1_146 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_146_ok : coreOK (setting 179 500 29) start finish core1_146 = true := by
  apply direct_ok <;> decide +kernel

def core1_147 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (25, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_147_ok : coreOK (setting 179 500 29) start finish core1_147 = true := by
  apply direct_ok <;> decide +kernel

def core1_148 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .symmetric 5 (some (2, 2))), (28, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core1_148_ok : coreOK (setting 179 500 29) start finish core1_148 = true := by
  apply direct_ok <;> decide +kernel

def core1_149 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_149_ok : coreOK (setting 179 500 29) start finish core1_149 = true := by
  apply direct_ok <;> decide +kernel

def core1_150 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (3, 2))), (5, .symmetric 5 (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_150_ok : coreOK (setting 179 500 29) start finish core1_150 = true := by
  apply direct_ok <;> decide +kernel

def core1_151 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (4, 2))), (4, .symmetric 7 (some (3, 2))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_151_ok : coreOK (setting 179 500 29) start finish core1_151 = true := by
  apply direct_ok <;> decide +kernel

def core1_152 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11, 16, 17, 21, 22, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (4, 2))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (2, 2))), (27, .packing (some (4, 2))), (28, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_152_ok : coreOK (setting 179 500 32) start finish core1_152 = true := by
  apply direct_ok <;> decide +kernel

def core1_153 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 10, 14, 15, 19, 23, 24, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (4, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (15, .packing (some (3, 1))), (19, .packing (some (2, 2))), (23, .packing (some (1, 3))), (24, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_153_ok : coreOK (setting 179 500 32) start finish core1_153 = true := by
  apply direct_ok <;> decide +kernel

def core1_154 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 16, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_154_ok : coreOK (setting 179 500 32) start finish core1_154 = true := by
  apply direct_ok <;> decide +kernel

def core1_155 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 17, 21, 24, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_155_ok : coreOK (setting 179 500 32) start finish core1_155 = true := by
  apply direct_ok <;> decide +kernel

def core1_156 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16, 17, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_156_ok : coreOK (setting 179 500 32) start finish core1_156 = true := by
  apply direct_ok <;> decide +kernel

def core1_157 : CoreCert :=
  ⟨4, [0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (2, 2))), (28, .symmetric 7 (some (3, 2))), (29, .packing (some (4, 2))), (30, .packing (some (1, 3))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_157_ok : coreOK (setting 179 500 32) start finish core1_157 = true := by
  apply direct_ok <;> decide +kernel

def core1_158 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13, 16, 19, 22, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 2))), (6, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (4, 2))), (22, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_158_ok : coreOK (setting 179 500 32) start finish core1_158 = true := by
  apply direct_ok <;> decide +kernel

def core1_159 : CoreCert :=
  ⟨4, [0, 3, 7, 10, 14, 17, 21, 24, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (1, 3))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (4, 2))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_159_ok : coreOK (setting 179 500 32) start finish core1_159 = true := by
  apply direct_ok <;> decide +kernel

def core1_160 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 16, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_160_ok : coreOK (setting 179 500 32) start finish core1_160 = true := by
  apply direct_ok <;> decide +kernel

def core1_161 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 19, 23, 24, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_161_ok : coreOK (setting 179 500 32) start finish core1_161 = true := by
  apply direct_ok <;> decide +kernel

def core1_162 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14, 16, 21, 23, 25, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (16, .packing (some (1, 3))), (21, .packing (some (3, 1))), (23, .packing (some (1, 3))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_162_ok : coreOK (setting 179 500 32) start finish core1_162 = true := by
  apply direct_ok <;> decide +kernel

def core1_163 : CoreCert :=
  ⟨4, [0, 7, 9, 11, 13, 15, 17, 24, 26, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .packing (some (4, 2))), (15, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (26, .packing (some (2, 2))), (28, .symmetric 7 (some (3, 2))), (30, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_163_ok : coreOK (setting 179 500 32) start finish core1_163 = true := by
  apply direct_ok <;> decide +kernel

def core1_164 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 17, 18, 19, 20, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (17, .packing (some (1, 3))), (18, .packing (some (3, 2))), (19, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_164_ok : coreOK (setting 179 500 32) start finish core1_164 = true := by
  apply direct_ok <;> decide +kernel

def core1_165 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_165_ok : coreOK (setting 179 500 32) start finish core1_165 = true := by
  apply direct_ok <;> decide +kernel

def core1_166 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_166_ok : coreOK (setting 179 500 32) start finish core1_166 = true := by
  apply direct_ok <;> decide +kernel

def core1_167 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_167_ok : coreOK (setting 179 500 32) start finish core1_167 = true := by
  apply direct_ok <;> decide +kernel

def core1_168 : CoreCert :=
  ⟨16, [0, 1, 4, 7, 10, 13, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (10, .packing (some (3, 2))), (13, .packing (some (1, 3))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_168_ok : coreOK (setting 179 500 32) start finish core1_168 = true := by
  apply direct_ok <;> decide +kernel

def core1_169 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_169_ok : coreOK (setting 179 500 32) start finish core1_169 = true := by
  apply direct_ok <;> decide +kernel

def core1_170 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_170_ok : coreOK (setting 179 500 32) start finish core1_170 = true := by
  apply direct_ok <;> decide +kernel

def core1_171 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 11, 12, 17, 22, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (6, .packing (some (3, 2))), (7, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (27, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_171_ok : coreOK (setting 179 500 32) start finish core1_171 = true := by
  apply direct_ok <;> decide +kernel

def core1_172 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 12, 13, 19, 20, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_172_ok : coreOK (setting 179 500 32) start finish core1_172 = true := by
  apply direct_ok <;> decide +kernel

def core1_173 : CoreCert :=
  ⟨16, [0, 1, 9, 10, 11, 12, 20, 21, 22, 23, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_173_ok : coreOK (setting 179 500 32) start finish core1_173 = true := by
  apply direct_ok <;> decide +kernel

def core1_174 : CoreCert :=
  ⟨16, [0, 2, 4, 9, 11, 13, 18, 20, 25, 27, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (1, 3))), (27, .packing (some (2, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_174_ok : coreOK (setting 179 500 32) start finish core1_174 = true := by
  apply direct_ok <;> decide +kernel

def core1_175 : CoreCert :=
  ⟨16, [0, 2, 4, 11, 13, 15, 17, 19, 21, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (1, 3))), (17, .packing (some (1, 3))), (19, .packing (some (2, 2))), (21, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_175_ok : coreOK (setting 179 500 32) start finish core1_175 = true := by
  apply direct_ok <;> decide +kernel

def core1_176 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 14, 18, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (11, .packing (some (2, 2))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (21, .packing (some (2, 2))), (25, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_176_ok : coreOK (setting 179 500 32) start finish core1_176 = true := by
  apply direct_ok <;> decide +kernel

def core1_177 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_177_ok : coreOK (setting 179 500 32) start finish core1_177 = true := by
  apply direct_ok <;> decide +kernel

def core1_178 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_178_ok : coreOK (setting 179 500 32) start finish core1_178 = true := by
  apply direct_ok <;> decide +kernel

def core1_179 : CoreCert :=
  ⟨16, [0, 3, 5, 7, 12, 14, 19, 21, 23, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_179_ok : coreOK (setting 179 500 32) start finish core1_179 = true := by
  apply direct_ok <;> decide +kernel

def core1_180 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_180_ok : coreOK (setting 179 500 32) start finish core1_180 = true := by
  apply direct_ok <;> decide +kernel

def core1_181 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 19, 22, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (1, 3))), (22, .packing (some (3, 2))), (25, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_181_ok : coreOK (setting 179 500 32) start finish core1_181 = true := by
  apply direct_ok <;> decide +kernel

def core1_182 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_182_ok : coreOK (setting 179 500 32) start finish core1_182 = true := by
  apply direct_ok <;> decide +kernel

def core1_183 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_183_ok : coreOK (setting 179 500 32) start finish core1_183 = true := by
  apply direct_ok <;> decide +kernel

def core1_184 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 10, 15, 20, 21, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (15, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (25, .packing (some (3, 1))), (26, .packing (some (3, 2))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_184_ok : coreOK (setting 179 500 32) start finish core1_184 = true := by
  apply direct_ok <;> decide +kernel

def core1_185 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 13, 14, 18, 19, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (9, .packing (some (1, 3))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (19, .packing (some (3, 1))), (23, .packing (some (1, 3))), (27, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_185_ok : coreOK (setting 179 500 32) start finish core1_185 = true := by
  apply direct_ok <;> decide +kernel

def core1_186 : CoreCert :=
  ⟨16, [0, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (1, 3))), (7, .packing (some (3, 1))), (10, .packing (some (3, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2))), (17, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_186_ok : coreOK (setting 179 500 32) start finish core1_186 = true := by
  apply direct_ok <;> decide +kernel

def core1_187 : CoreCert :=
  ⟨16, [0, 11, 12, 13, 14, 15, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (2, 2))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_187_ok : coreOK (setting 179 500 32) start finish core1_187 = true := by
  apply direct_ok <;> decide +kernel

def core1_188 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 34, 35], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_188_ok : coreOK (setting 179 500 36) start finish core1_188 = true := by
  apply direct_ok <;> decide +kernel

def core1_189 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 13, 18, 21, 23, 26, 31, 34], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 2))), (8, .packing (some (2, 2))), (10, .packing (some (3, 1))), (13, .packing (some (1, 3))), (18, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 2))), (26, .packing (some (2, 2))), (31, .packing (some (1, 3))), (34, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_189_ok : coreOK (setting 179 500 36) start finish core1_189 = true := by
  apply direct_ok <;> decide +kernel

def core1_190 : CoreCert :=
  ⟨12, [0, 3, 7, 10, 11, 14, 18, 21, 22, 25, 29, 32], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (10, .packing (some (3, 1))), (11, .packing (some (3, 2))), (14, .packing (some (2, 2))), (18, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 1))), (25, .packing (some (1, 3))), (29, .packing (some (3, 2))), (32, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_190_ok : coreOK (setting 179 500 36) start finish core1_190 = true := by
  apply direct_ok <;> decide +kernel

def core1_191 : CoreCert :=
  ⟨2, [0, 5, 7, 9, 14, 16, 18, 23, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (5, 1))), (9, .packing (some (1, 3))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (23, .packing (some (3, 1))), (25, .packing (some (2, 2))), (27, .packing (some (1, 3))), (29, .symmetric 4 (some (3, 1))), (34, .packing (some (3, 1))), (36, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_191_ok : coreOK (setting 179 500 38) start finish core1_191 = true := by
  apply direct_ok <;> decide +kernel

def core1_192 : CoreCert :=
  ⟨4, [0, 1, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_192_ok : coreOK (setting 179 500 38) start finish core1_192 = true := by
  apply direct_ok <;> decide +kernel

def core1_193 : CoreCert :=
  ⟨6, [0, 1, 15, 16, 17, 18, 19, 20, 21, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (15, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))), (21, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_193_ok : coreOK (setting 179 500 38) start finish core1_193 = true := by
  apply direct_ok <;> decide +kernel

def core1_194 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 11, 16, 18, 20, 25, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (16, .packing (some (3, 1))), (18, .packing (some (1, 3))), (20, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (5, 1))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_194_ok : coreOK (setting 179 500 38) start finish core1_194 = true := by
  apply direct_ok <;> decide +kernel

def core1_195 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (2, 2))), (22, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_195_ok : coreOK (setting 179 500 38) start finish core1_195 = true := by
  apply direct_ok <;> decide +kernel

def core1_196 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .symmetric 7 (some (5, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (2, 2))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_196_ok : coreOK (setting 179 500 38) start finish core1_196 = true := by
  apply direct_ok <;> decide +kernel

def core1_197 : CoreCert :=
  ⟨14, [0, 2, 4, 9, 11, 13, 18, 20, 22, 27, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (1, 3))), (13, .symmetric 4 (some (3, 1))), (18, .packing (some (2, 2))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (27, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (2, 2))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_197_ok : coreOK (setting 179 500 38) start finish core1_197 = true := by
  apply direct_ok <;> decide +kernel

def core1_198 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))), (22, .packing (some (2, 2))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (37, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_198_ok : coreOK (setting 179 500 38) start finish core1_198 = true := by
  apply direct_ok <;> decide +kernel

def core1_199 : CoreCert :=
  ⟨18, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (1, 3))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_199_ok : coreOK (setting 179 500 38) start finish core1_199 = true := by
  apply direct_ok <;> decide +kernel

def core1_200 : CoreCert :=
  ⟨20, [0, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (1, 3))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_200_ok : coreOK (setting 179 500 38) start finish core1_200 = true := by
  apply direct_ok <;> decide +kernel

def core1_201 : CoreCert :=
  ⟨22, [0, 1, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_201_ok : coreOK (setting 179 500 38) start finish core1_201 = true := by
  apply direct_ok <;> decide +kernel

def core1_202 : CoreCert :=
  ⟨24, [0, 5, 7, 9, 11, 16, 18, 20, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (20, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (27, .packing (some (1, 3))), (29, .packing (some (1, 3))), (34, .packing (some (3, 1))), (36, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_202_ok : coreOK (setting 179 500 38) start finish core1_202 = true := by
  apply direct_ok <;> decide +kernel

def core1_203 : CoreCert :=
  ⟨26, [0, 1, 2, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 7 (some (5, 1))), (21, .packing (some (3, 1))), (35, .symmetric 4 (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_203_ok : coreOK (setting 179 500 38) start finish core1_203 = true := by
  apply direct_ok <;> decide +kernel

def core1_204 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (3, 2))), (21, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_204_ok : coreOK (setting 179 500 38) start finish core1_204 = true := by
  apply direct_ok <;> decide +kernel

def core1_205 : CoreCert :=
  ⟨30, [0, 2, 7, 9, 11, 13, 18, 20, 22, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (5, 1))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .packing (some (1, 3))), (22, .packing (some (3, 1))), (27, .packing (some (2, 2))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_205_ok : coreOK (setting 179 500 38) start finish core1_205 = true := by
  apply direct_ok <;> decide +kernel

def core1_206 : CoreCert :=
  ⟨32, [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (2, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (5, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (37, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core1_206_ok : coreOK (setting 179 500 38) start finish core1_206 = true := by
  apply direct_ok <;> decide +kernel

def core1_207 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (3, 1))), (18, .symmetric 4 (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (5, 1))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_207_ok : coreOK (setting 179 500 38) start finish core1_207 = true := by
  apply direct_ok <;> decide +kernel

def core1_208 : CoreCert :=
  ⟨36, [0, 2, 4, 9, 11, 13, 15, 20, 22, 24, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (1, 3))), (13, .packing (some (2, 2))), (15, .packing (some (3, 1))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (24, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (5, 1))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_208_ok : coreOK (setting 179 500 38) start finish core1_208 = true := by
  apply direct_ok <;> decide +kernel

def core1_209 : CoreCert :=
  ⟨1, [0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .symmetric 4 (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_209_ok : coreOK (setting 179 500 41) start finish core1_209 = true := by
  apply direct_ok <;> decide +kernel

def core1_210 : CoreCert :=
  ⟨4, [0, 1, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_210_ok : coreOK (setting 179 500 41) start finish core1_210 = true := by
  apply direct_ok <;> decide +kernel

def core1_211 : CoreCert :=
  ⟨7, [0, 1, 2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_211_ok : coreOK (setting 179 500 41) start finish core1_211 = true := by
  apply direct_ok <;> decide +kernel

def core1_212 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_212_ok : coreOK (setting 179 500 41) start finish core1_212 = true := by
  apply direct_ok <;> decide +kernel

def core1_213 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (2, 2))), (37, .symmetric 7 (some (5, 1))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_213_ok : coreOK (setting 179 500 41) start finish core1_213 = true := by
  apply direct_ok <;> decide +kernel

def core1_214 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (5, 1))), (38, .packing (some (3, 2))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_214_ok : coreOK (setting 179 500 41) start finish core1_214 = true := by
  apply direct_ok <;> decide +kernel

def core1_215 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_215_ok : coreOK (setting 179 500 41) start finish core1_215 = true := by
  apply direct_ok <;> decide +kernel

def core1_216 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_216_ok : coreOK (setting 179 500 41) start finish core1_216 = true := by
  apply direct_ok <;> decide +kernel

def core1_217 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (3, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_217_ok : coreOK (setting 179 500 41) start finish core1_217 = true := by
  apply direct_ok <;> decide +kernel

def core1_218 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (5, 1))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_218_ok : coreOK (setting 179 500 41) start finish core1_218 = true := by
  apply direct_ok <;> decide +kernel

def core1_219 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_219_ok : coreOK (setting 179 500 41) start finish core1_219 = true := by
  apply direct_ok <;> decide +kernel

def core1_220 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core1_220_ok : coreOK (setting 179 500 41) start finish core1_220 = true := by
  apply direct_ok <;> decide +kernel

def core1_221 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (5, 1))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_221_ok : coreOK (setting 179 500 41) start finish core1_221 = true := by
  apply direct_ok <;> decide +kernel

def core1_222 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_222_ok : coreOK (setting 179 500 41) start finish core1_222 = true := by
  apply direct_ok <;> decide +kernel

def core1_223 : CoreCert :=
  ⟨1, [0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (3, 2))), (41, .packing (some (3, 2))), (42, .packing (some (1, 3))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_223_ok : coreOK (setting 179 500 47) start finish core1_223 = true := by
  apply direct_ok <;> decide +kernel

def core1_224 : CoreCert :=
  ⟨4, [0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (3, 2))), (41, .packing (some (3, 2))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_224_ok : coreOK (setting 179 500 47) start finish core1_224 = true := by
  apply direct_ok <;> decide +kernel

def core1_225 : CoreCert :=
  ⟨7, [0, 1, 2, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (3, 2))), (2, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (3, 2))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_225_ok : coreOK (setting 179 500 47) start finish core1_225 = true := by
  apply direct_ok <;> decide +kernel

def core1_226 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (3, 2))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_226_ok : coreOK (setting 179 500 47) start finish core1_226 = true := by
  apply direct_ok <;> decide +kernel

def core1_227 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (2, 2))), (41, .packing (some (2, 2))), (42, .packing (some (3, 2))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_227_ok : coreOK (setting 179 500 47) start finish core1_227 = true := by
  apply direct_ok <;> decide +kernel

def core1_228 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (3, 2))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_228_ok : coreOK (setting 179 500 47) start finish core1_228 = true := by
  apply direct_ok <;> decide +kernel

def core1_229 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (2, 2))), (43, .symmetric 7 (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_229_ok : coreOK (setting 179 500 47) start finish core1_229 = true := by
  apply direct_ok <;> decide +kernel

def core1_230 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (2, 2))), (43, .packing (some (3, 2))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_230_ok : coreOK (setting 179 500 47) start finish core1_230 = true := by
  apply direct_ok <;> decide +kernel

def core1_231 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (3, 2))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_231_ok : coreOK (setting 179 500 47) start finish core1_231 = true := by
  apply direct_ok <;> decide +kernel

def core1_232 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (3, 2))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_232_ok : coreOK (setting 179 500 47) start finish core1_232 = true := by
  apply direct_ok <;> decide +kernel

def core1_233 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .symmetric 4 (some (3, 1))), (44, .packing (some (2, 2))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_233_ok : coreOK (setting 179 500 47) start finish core1_233 = true := by
  apply direct_ok <;> decide +kernel

def core1_234 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (43, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_234_ok : coreOK (setting 179 500 47) start finish core1_234 = true := by
  apply direct_ok <;> decide +kernel

def core1_235 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (2, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core1_235_ok : coreOK (setting 179 500 47) start finish core1_235 = true := by
  apply direct_ok <;> decide +kernel

def core1_236 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (45, .packing (some (3, 1))), (46, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core1_236_ok : coreOK (setting 179 500 47) start finish core1_236 = true := by
  apply direct_ok <;> decide +kernel

def core1_237 : CoreCert :=
  ⟨43, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (3, 2))), (7, .packing (some (3, 2))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (46, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_237_ok : coreOK (setting 179 500 47) start finish core1_237 = true := by
  apply direct_ok <;> decide +kernel

def core1_238 : CoreCert :=
  ⟨46, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (1, 3))), (6, .packing (some (3, 2))), (7, .packing (some (3, 2))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core1_238_ok : coreOK (setting 179 500 47) start finish core1_238 = true := by
  apply direct_ok <;> decide +kernel

def certs1 : List (ℕ × CoreCert) :=
  [(13, core1_0), (13, core1_1), (13, core1_2), (13, core1_3), (13, core1_4), (13, core1_5), (13, core1_6),
   (13, core1_7), (13, core1_8), (13, core1_9), (13, core1_10), (13, core1_11), (13, core1_12), (13, core1_13),
   (13, core1_14), (16, core1_15), (16, core1_16), (16, core1_17), (16, core1_18), (16, core1_19), (16, core1_20),
   (16, core1_21), (16, core1_22), (16, core1_23), (16, core1_24), (16, core1_25), (16, core1_26), (16, core1_27),
   (16, core1_28), (16, core1_29), (16, core1_30), (16, core1_31), (16, core1_32), (16, core1_33), (16, core1_34),
   (16, core1_35), (16, core1_36), (16, core1_37), (16, core1_38), (16, core1_39), (16, core1_40), (16, core1_41),
   (16, core1_42), (16, core1_43), (16, core1_44), (16, core1_45), (16, core1_46), (16, core1_47), (16, core1_48),
   (16, core1_49), (16, core1_50), (16, core1_51), (16, core1_52), (16, core1_53), (16, core1_54), (16, core1_55),
   (16, core1_56), (16, core1_57), (16, core1_58), (16, core1_59), (16, core1_60), (16, core1_61), (16, core1_62),
   (16, core1_63), (16, core1_64), (16, core1_65), (16, core1_66), (16, core1_67), (16, core1_68), (16, core1_69),
   (16, core1_70), (16, core1_71), (16, core1_72), (16, core1_73), (16, core1_74), (16, core1_75), (16, core1_76),
   (16, core1_77), (16, core1_78), (16, core1_79), (16, core1_80), (16, core1_81), (16, core1_82), (16, core1_83),
   (16, core1_84), (17, core1_85), (17, core1_86), (17, core1_87), (17, core1_88), (17, core1_89), (17, core1_90),
   (18, core1_91), (18, core1_92), (18, core1_93), (19, core1_94), (19, core1_95), (19, core1_96), (19, core1_97),
   (19, core1_98), (19, core1_99), (19, core1_100), (19, core1_101), (19, core1_102), (19, core1_103), (19, core1_104),
   (19, core1_105), (19, core1_106), (19, core1_107), (19, core1_108), (19, core1_109), (19, core1_110), (19, core1_111),
   (19, core1_112), (19, core1_113), (19, core1_114), (19, core1_115), (19, core1_116), (19, core1_117), (23, core1_118),
   (23, core1_119), (23, core1_120), (23, core1_121), (23, core1_122), (23, core1_123), (23, core1_124), (23, core1_125),
   (24, core1_126), (24, core1_127), (24, core1_128), (24, core1_129), (26, core1_130), (26, core1_131), (26, core1_132),
   (26, core1_133), (26, core1_134), (26, core1_135), (26, core1_136), (26, core1_137), (26, core1_138), (26, core1_139),
   (26, core1_140), (26, core1_141), (29, core1_142), (29, core1_143), (29, core1_144), (29, core1_145), (29, core1_146),
   (29, core1_147), (29, core1_148), (29, core1_149), (29, core1_150), (29, core1_151), (32, core1_152), (32, core1_153),
   (32, core1_154), (32, core1_155), (32, core1_156), (32, core1_157), (32, core1_158), (32, core1_159), (32, core1_160),
   (32, core1_161), (32, core1_162), (32, core1_163), (32, core1_164), (32, core1_165), (32, core1_166), (32, core1_167),
   (32, core1_168), (32, core1_169), (32, core1_170), (32, core1_171), (32, core1_172), (32, core1_173), (32, core1_174),
   (32, core1_175), (32, core1_176), (32, core1_177), (32, core1_178), (32, core1_179), (32, core1_180), (32, core1_181),
   (32, core1_182), (32, core1_183), (32, core1_184), (32, core1_185), (32, core1_186), (32, core1_187), (36, core1_188),
   (36, core1_189), (36, core1_190), (38, core1_191), (38, core1_192), (38, core1_193), (38, core1_194), (38, core1_195),
   (38, core1_196), (38, core1_197), (38, core1_198), (38, core1_199), (38, core1_200), (38, core1_201), (38, core1_202),
   (38, core1_203), (38, core1_204), (38, core1_205), (38, core1_206), (38, core1_207), (38, core1_208), (41, core1_209),
   (41, core1_210), (41, core1_211), (41, core1_212), (41, core1_213), (41, core1_214), (41, core1_215), (41, core1_216),
   (41, core1_217), (41, core1_218), (41, core1_219), (41, core1_220), (41, core1_221), (41, core1_222), (47, core1_223),
   (47, core1_224), (47, core1_225), (47, core1_226), (47, core1_227), (47, core1_228), (47, core1_229), (47, core1_230),
   (47, core1_231), (47, core1_232), (47, core1_233), (47, core1_234), (47, core1_235), (47, core1_236), (47, core1_237),
   (47, core1_238)]

theorem certs1_ok : certs1.all (fun r => coreOK (setting 179 500 r.1) start finish r.2) = true := by
  unfold certs1
  refine all_cons_ok core1_0_ok ?_
  refine all_cons_ok core1_1_ok ?_
  refine all_cons_ok core1_2_ok ?_
  refine all_cons_ok core1_3_ok ?_
  refine all_cons_ok core1_4_ok ?_
  refine all_cons_ok core1_5_ok ?_
  refine all_cons_ok core1_6_ok ?_
  refine all_cons_ok core1_7_ok ?_
  refine all_cons_ok core1_8_ok ?_
  refine all_cons_ok core1_9_ok ?_
  refine all_cons_ok core1_10_ok ?_
  refine all_cons_ok core1_11_ok ?_
  refine all_cons_ok core1_12_ok ?_
  refine all_cons_ok core1_13_ok ?_
  refine all_cons_ok core1_14_ok ?_
  refine all_cons_ok core1_15_ok ?_
  refine all_cons_ok core1_16_ok ?_
  refine all_cons_ok core1_17_ok ?_
  refine all_cons_ok core1_18_ok ?_
  refine all_cons_ok core1_19_ok ?_
  refine all_cons_ok core1_20_ok ?_
  refine all_cons_ok core1_21_ok ?_
  refine all_cons_ok core1_22_ok ?_
  refine all_cons_ok core1_23_ok ?_
  refine all_cons_ok core1_24_ok ?_
  refine all_cons_ok core1_25_ok ?_
  refine all_cons_ok core1_26_ok ?_
  refine all_cons_ok core1_27_ok ?_
  refine all_cons_ok core1_28_ok ?_
  refine all_cons_ok core1_29_ok ?_
  refine all_cons_ok core1_30_ok ?_
  refine all_cons_ok core1_31_ok ?_
  refine all_cons_ok core1_32_ok ?_
  refine all_cons_ok core1_33_ok ?_
  refine all_cons_ok core1_34_ok ?_
  refine all_cons_ok core1_35_ok ?_
  refine all_cons_ok core1_36_ok ?_
  refine all_cons_ok core1_37_ok ?_
  refine all_cons_ok core1_38_ok ?_
  refine all_cons_ok core1_39_ok ?_
  refine all_cons_ok core1_40_ok ?_
  refine all_cons_ok core1_41_ok ?_
  refine all_cons_ok core1_42_ok ?_
  refine all_cons_ok core1_43_ok ?_
  refine all_cons_ok core1_44_ok ?_
  refine all_cons_ok core1_45_ok ?_
  refine all_cons_ok core1_46_ok ?_
  refine all_cons_ok core1_47_ok ?_
  refine all_cons_ok core1_48_ok ?_
  refine all_cons_ok core1_49_ok ?_
  refine all_cons_ok core1_50_ok ?_
  refine all_cons_ok core1_51_ok ?_
  refine all_cons_ok core1_52_ok ?_
  refine all_cons_ok core1_53_ok ?_
  refine all_cons_ok core1_54_ok ?_
  refine all_cons_ok core1_55_ok ?_
  refine all_cons_ok core1_56_ok ?_
  refine all_cons_ok core1_57_ok ?_
  refine all_cons_ok core1_58_ok ?_
  refine all_cons_ok core1_59_ok ?_
  refine all_cons_ok core1_60_ok ?_
  refine all_cons_ok core1_61_ok ?_
  refine all_cons_ok core1_62_ok ?_
  refine all_cons_ok core1_63_ok ?_
  refine all_cons_ok core1_64_ok ?_
  refine all_cons_ok core1_65_ok ?_
  refine all_cons_ok core1_66_ok ?_
  refine all_cons_ok core1_67_ok ?_
  refine all_cons_ok core1_68_ok ?_
  refine all_cons_ok core1_69_ok ?_
  refine all_cons_ok core1_70_ok ?_
  refine all_cons_ok core1_71_ok ?_
  refine all_cons_ok core1_72_ok ?_
  refine all_cons_ok core1_73_ok ?_
  refine all_cons_ok core1_74_ok ?_
  refine all_cons_ok core1_75_ok ?_
  refine all_cons_ok core1_76_ok ?_
  refine all_cons_ok core1_77_ok ?_
  refine all_cons_ok core1_78_ok ?_
  refine all_cons_ok core1_79_ok ?_
  refine all_cons_ok core1_80_ok ?_
  refine all_cons_ok core1_81_ok ?_
  refine all_cons_ok core1_82_ok ?_
  refine all_cons_ok core1_83_ok ?_
  refine all_cons_ok core1_84_ok ?_
  refine all_cons_ok core1_85_ok ?_
  refine all_cons_ok core1_86_ok ?_
  refine all_cons_ok core1_87_ok ?_
  refine all_cons_ok core1_88_ok ?_
  refine all_cons_ok core1_89_ok ?_
  refine all_cons_ok core1_90_ok ?_
  refine all_cons_ok core1_91_ok ?_
  refine all_cons_ok core1_92_ok ?_
  refine all_cons_ok core1_93_ok ?_
  refine all_cons_ok core1_94_ok ?_
  refine all_cons_ok core1_95_ok ?_
  refine all_cons_ok core1_96_ok ?_
  refine all_cons_ok core1_97_ok ?_
  refine all_cons_ok core1_98_ok ?_
  refine all_cons_ok core1_99_ok ?_
  refine all_cons_ok core1_100_ok ?_
  refine all_cons_ok core1_101_ok ?_
  refine all_cons_ok core1_102_ok ?_
  refine all_cons_ok core1_103_ok ?_
  refine all_cons_ok core1_104_ok ?_
  refine all_cons_ok core1_105_ok ?_
  refine all_cons_ok core1_106_ok ?_
  refine all_cons_ok core1_107_ok ?_
  refine all_cons_ok core1_108_ok ?_
  refine all_cons_ok core1_109_ok ?_
  refine all_cons_ok core1_110_ok ?_
  refine all_cons_ok core1_111_ok ?_
  refine all_cons_ok core1_112_ok ?_
  refine all_cons_ok core1_113_ok ?_
  refine all_cons_ok core1_114_ok ?_
  refine all_cons_ok core1_115_ok ?_
  refine all_cons_ok core1_116_ok ?_
  refine all_cons_ok core1_117_ok ?_
  refine all_cons_ok core1_118_ok ?_
  refine all_cons_ok core1_119_ok ?_
  refine all_cons_ok core1_120_ok ?_
  refine all_cons_ok core1_121_ok ?_
  refine all_cons_ok core1_122_ok ?_
  refine all_cons_ok core1_123_ok ?_
  refine all_cons_ok core1_124_ok ?_
  refine all_cons_ok core1_125_ok ?_
  refine all_cons_ok core1_126_ok ?_
  refine all_cons_ok core1_127_ok ?_
  refine all_cons_ok core1_128_ok ?_
  refine all_cons_ok core1_129_ok ?_
  refine all_cons_ok core1_130_ok ?_
  refine all_cons_ok core1_131_ok ?_
  refine all_cons_ok core1_132_ok ?_
  refine all_cons_ok core1_133_ok ?_
  refine all_cons_ok core1_134_ok ?_
  refine all_cons_ok core1_135_ok ?_
  refine all_cons_ok core1_136_ok ?_
  refine all_cons_ok core1_137_ok ?_
  refine all_cons_ok core1_138_ok ?_
  refine all_cons_ok core1_139_ok ?_
  refine all_cons_ok core1_140_ok ?_
  refine all_cons_ok core1_141_ok ?_
  refine all_cons_ok core1_142_ok ?_
  refine all_cons_ok core1_143_ok ?_
  refine all_cons_ok core1_144_ok ?_
  refine all_cons_ok core1_145_ok ?_
  refine all_cons_ok core1_146_ok ?_
  refine all_cons_ok core1_147_ok ?_
  refine all_cons_ok core1_148_ok ?_
  refine all_cons_ok core1_149_ok ?_
  refine all_cons_ok core1_150_ok ?_
  refine all_cons_ok core1_151_ok ?_
  refine all_cons_ok core1_152_ok ?_
  refine all_cons_ok core1_153_ok ?_
  refine all_cons_ok core1_154_ok ?_
  refine all_cons_ok core1_155_ok ?_
  refine all_cons_ok core1_156_ok ?_
  refine all_cons_ok core1_157_ok ?_
  refine all_cons_ok core1_158_ok ?_
  refine all_cons_ok core1_159_ok ?_
  refine all_cons_ok core1_160_ok ?_
  refine all_cons_ok core1_161_ok ?_
  refine all_cons_ok core1_162_ok ?_
  refine all_cons_ok core1_163_ok ?_
  refine all_cons_ok core1_164_ok ?_
  refine all_cons_ok core1_165_ok ?_
  refine all_cons_ok core1_166_ok ?_
  refine all_cons_ok core1_167_ok ?_
  refine all_cons_ok core1_168_ok ?_
  refine all_cons_ok core1_169_ok ?_
  refine all_cons_ok core1_170_ok ?_
  refine all_cons_ok core1_171_ok ?_
  refine all_cons_ok core1_172_ok ?_
  refine all_cons_ok core1_173_ok ?_
  refine all_cons_ok core1_174_ok ?_
  refine all_cons_ok core1_175_ok ?_
  refine all_cons_ok core1_176_ok ?_
  refine all_cons_ok core1_177_ok ?_
  refine all_cons_ok core1_178_ok ?_
  refine all_cons_ok core1_179_ok ?_
  refine all_cons_ok core1_180_ok ?_
  refine all_cons_ok core1_181_ok ?_
  refine all_cons_ok core1_182_ok ?_
  refine all_cons_ok core1_183_ok ?_
  refine all_cons_ok core1_184_ok ?_
  refine all_cons_ok core1_185_ok ?_
  refine all_cons_ok core1_186_ok ?_
  refine all_cons_ok core1_187_ok ?_
  refine all_cons_ok core1_188_ok ?_
  refine all_cons_ok core1_189_ok ?_
  refine all_cons_ok core1_190_ok ?_
  refine all_cons_ok core1_191_ok ?_
  refine all_cons_ok core1_192_ok ?_
  refine all_cons_ok core1_193_ok ?_
  refine all_cons_ok core1_194_ok ?_
  refine all_cons_ok core1_195_ok ?_
  refine all_cons_ok core1_196_ok ?_
  refine all_cons_ok core1_197_ok ?_
  refine all_cons_ok core1_198_ok ?_
  refine all_cons_ok core1_199_ok ?_
  refine all_cons_ok core1_200_ok ?_
  refine all_cons_ok core1_201_ok ?_
  refine all_cons_ok core1_202_ok ?_
  refine all_cons_ok core1_203_ok ?_
  refine all_cons_ok core1_204_ok ?_
  refine all_cons_ok core1_205_ok ?_
  refine all_cons_ok core1_206_ok ?_
  refine all_cons_ok core1_207_ok ?_
  refine all_cons_ok core1_208_ok ?_
  refine all_cons_ok core1_209_ok ?_
  refine all_cons_ok core1_210_ok ?_
  refine all_cons_ok core1_211_ok ?_
  refine all_cons_ok core1_212_ok ?_
  refine all_cons_ok core1_213_ok ?_
  refine all_cons_ok core1_214_ok ?_
  refine all_cons_ok core1_215_ok ?_
  refine all_cons_ok core1_216_ok ?_
  refine all_cons_ok core1_217_ok ?_
  refine all_cons_ok core1_218_ok ?_
  refine all_cons_ok core1_219_ok ?_
  refine all_cons_ok core1_220_ok ?_
  refine all_cons_ok core1_221_ok ?_
  refine all_cons_ok core1_222_ok ?_
  refine all_cons_ok core1_223_ok ?_
  refine all_cons_ok core1_224_ok ?_
  refine all_cons_ok core1_225_ok ?_
  refine all_cons_ok core1_226_ok ?_
  refine all_cons_ok core1_227_ok ?_
  refine all_cons_ok core1_228_ok ?_
  refine all_cons_ok core1_229_ok ?_
  refine all_cons_ok core1_230_ok ?_
  refine all_cons_ok core1_231_ok ?_
  refine all_cons_ok core1_232_ok ?_
  refine all_cons_ok core1_233_ok ?_
  refine all_cons_ok core1_234_ok ?_
  refine all_cons_ok core1_235_ok ?_
  refine all_cons_ok core1_236_ok ?_
  refine all_cons_ok core1_237_ok ?_
  refine all_cons_ok core1_238_ok ?_
  rfl

end Erdos361.Certificates.Row26Left.RatedWidths
