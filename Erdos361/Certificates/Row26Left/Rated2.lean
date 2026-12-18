module

public import Erdos361.Certificates.Row26Left.RatedSettings

/-! # Width certificates at rate 89/250 (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RatedWidths

open MovingWidths

def core2_0 : CoreCert :=
  ⟨1, [0, 2, 3, 4], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_0_ok : coreOK (setting 89 250 13) start finish core2_0 = true := by
  apply direct_ok <;> decide +kernel

def core2_1 : CoreCert :=
  ⟨1, [0, 2, 3, 5], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_1_ok : coreOK (setting 89 250 13) start finish core2_1 = true := by
  apply direct_ok <;> decide +kernel

def core2_2 : CoreCert :=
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

private theorem core2_2_ok : coreOK (setting 89 250 13) start finish core2_2 = true := by decide +kernel

def core2_3 : CoreCert :=
  ⟨1, [0, 2, 5, 8], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (3, .packing (some (2, 1))), (5, .packing (some (2, 2))), (8, .symmetric 5 (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core2_3_ok : coreOK (setting 89 250 13) start finish core2_3 = true := by
  apply direct_ok <;> decide +kernel

def core2_4 : CoreCert :=
  ⟨1, [0, 3, 5, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_4_ok : coreOK (setting 89 250 13) start finish core2_4 = true := by
  apply direct_ok <;> decide +kernel

def core2_5 : CoreCert :=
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

private theorem core2_5_ok : coreOK (setting 89 250 13) start finish core2_5 = true := by decide +kernel

def core2_6 : CoreCert :=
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

private theorem core2_6_ok : coreOK (setting 89 250 13) start finish core2_6 = true := by decide +kernel

def core2_7 : CoreCert :=
  ⟨1, [0, 5, 6, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 2))), (6, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_7_ok : coreOK (setting 89 250 13) start finish core2_7 = true := by
  apply direct_ok <;> decide +kernel

def core2_8 : CoreCert :=
  ⟨1, [0, 5, 6, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (6, .symmetric 11 (some (8, 1))), (7, .packing (some (2, 1))), (11, .packing (some (2, 1))), (12, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core2_8_ok : coreOK (setting 89 250 13) start finish core2_8 = true := by
  apply direct_ok <;> decide +kernel

def core2_9 : CoreCert :=
  ⟨1, [0, 5, 8, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (8, .symmetric 5 (some (4, 1))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_9_ok : coreOK (setting 89 250 13) start finish core2_9 = true := by
  apply direct_ok <;> decide +kernel

def core2_10 : CoreCert :=
  ⟨1, [0, 5, 8, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (8, .packing (some (2, 2))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_10_ok : coreOK (setting 89 250 13) start finish core2_10 = true := by
  apply direct_ok <;> decide +kernel

def core2_11 : CoreCert :=
  ⟨1, [0, 6, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (5, 1))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_11_ok : coreOK (setting 89 250 13) start finish core2_11 = true := by
  apply direct_ok <;> decide +kernel

def core2_12 : CoreCert :=
  ⟨1, [0, 6, 11, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .packing (some (3, 2))), (7, .packing (some (2, 1))), (11, .packing (some (2, 2))), (12, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_12_ok : coreOK (setting 89 250 13) start finish core2_12 = true := by
  apply direct_ok <;> decide +kernel

def core2_13 : CoreCert :=
  ⟨1, [0, 8, 10, 12], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (12, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_13_ok : coreOK (setting 89 250 13) start finish core2_13 = true := by
  apply direct_ok <;> decide +kernel

def core2_14 : CoreCert :=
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

private theorem core2_14_ok : coreOK (setting 89 250 13) start finish core2_14 = true := by decide +kernel

def core2_15 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .symmetric 6 (some (5, 1))), (7, .packing (some (2, 1))), (11, .symmetric 12 (some (9, 1))), (12, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_15_ok : coreOK (setting 89 250 16) start finish core2_15 = true := by
  apply direct_ok <;> decide +kernel

def core2_16 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_16_ok : coreOK (setting 89 250 16) start finish core2_16 = true := by
  apply direct_ok <;> decide +kernel

def core2_17 : CoreCert :=
  ⟨4, [0, 1, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_17_ok : coreOK (setting 89 250 16) start finish core2_17 = true := by
  apply direct_ok <;> decide +kernel

def core2_18 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_18_ok : coreOK (setting 89 250 16) start finish core2_18 = true := by
  apply direct_ok <;> decide +kernel

def core2_19 : CoreCert :=
  ⟨4, [0, 1, 5, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_19_ok : coreOK (setting 89 250 16) start finish core2_19 = true := by
  apply direct_ok <;> decide +kernel

def core2_20 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (4, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_20_ok : coreOK (setting 89 250 16) start finish core2_20 = true := by
  apply direct_ok <;> decide +kernel

def core2_21 : CoreCert :=
  ⟨4, [0, 1, 7, 8, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (2, 2))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_21_ok : coreOK (setting 89 250 16) start finish core2_21 = true := by
  apply direct_ok <;> decide +kernel

def core2_22 : CoreCert :=
  ⟨4, [0, 1, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_22_ok : coreOK (setting 89 250 16) start finish core2_22 = true := by
  apply direct_ok <;> decide +kernel

def core2_23 : CoreCert :=
  ⟨4, [0, 1, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_23_ok : coreOK (setting 89 250 16) start finish core2_23 = true := by
  apply direct_ok <;> decide +kernel

def core2_24 : CoreCert :=
  ⟨4, [0, 1, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 1))), (15, .packing (some (4, 1)))], none, 1, false⟩]]⟩

private theorem core2_24_ok : coreOK (setting 89 250 16) start finish core2_24 = true := by
  apply direct_ok <;> decide +kernel

def core2_25 : CoreCert :=
  ⟨4, [0, 1, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_25_ok : coreOK (setting 89 250 16) start finish core2_25 = true := by
  apply direct_ok <;> decide +kernel

def core2_26 : CoreCert :=
  ⟨4, [0, 1, 9, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_26_ok : coreOK (setting 89 250 16) start finish core2_26 = true := by
  apply direct_ok <;> decide +kernel

def core2_27 : CoreCert :=
  ⟨4, [0, 1, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_27_ok : coreOK (setting 89 250 16) start finish core2_27 = true := by
  apply direct_ok <;> decide +kernel

def core2_28 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (14, .symmetric 6 (some (5, 1))), (15, .symmetric 12 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core2_28_ok : coreOK (setting 89 250 16) start finish core2_28 = true := by
  apply direct_ok <;> decide +kernel

def core2_29 : CoreCert :=
  ⟨4, [0, 3, 5, 6, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (5, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_29_ok : coreOK (setting 89 250 16) start finish core2_29 = true := by
  apply direct_ok <;> decide +kernel

def core2_30 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_30_ok : coreOK (setting 89 250 16) start finish core2_30 = true := by
  apply direct_ok <;> decide +kernel

def core2_31 : CoreCert :=
  ⟨4, [0, 3, 5, 7, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_31_ok : coreOK (setting 89 250 16) start finish core2_31 = true := by
  apply direct_ok <;> decide +kernel

def core2_32 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_32_ok : coreOK (setting 89 250 16) start finish core2_32 = true := by
  apply direct_ok <;> decide +kernel

def core2_33 : CoreCert :=
  ⟨4, [0, 3, 5, 8, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_33_ok : coreOK (setting 89 250 16) start finish core2_33 = true := by
  apply direct_ok <;> decide +kernel

def core2_34 : CoreCert :=
  ⟨4, [0, 3, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_34_ok : coreOK (setting 89 250 16) start finish core2_34 = true := by
  apply direct_ok <;> decide +kernel

def core2_35 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 12 (some (9, 1))), (6, .symmetric 6 (some (5, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_35_ok : coreOK (setting 89 250 16) start finish core2_35 = true := by
  apply direct_ok <;> decide +kernel

def core2_36 : CoreCert :=
  ⟨4, [0, 3, 7, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_36_ok : coreOK (setting 89 250 16) start finish core2_36 = true := by
  apply direct_ok <;> decide +kernel

def core2_37 : CoreCert :=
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

private theorem core2_37_ok : coreOK (setting 89 250 16) start finish core2_37 = true := by decide +kernel

def core2_38 : CoreCert :=
  ⟨4, [0, 3, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (2, 2))), (8, .packing none), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_38_ok : coreOK (setting 89 250 16) start finish core2_38 = true := by
  apply direct_ok <;> decide +kernel

def core2_39 : CoreCert :=
  ⟨4, [0, 3, 9, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_39_ok : coreOK (setting 89 250 16) start finish core2_39 = true := by
  apply direct_ok <;> decide +kernel

def core2_40 : CoreCert :=
  ⟨4, [0, 3, 11, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (11, .packing (some (3, 1))), (13, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_40_ok : coreOK (setting 89 250 16) start finish core2_40 = true := by
  apply direct_ok <;> decide +kernel

def core2_41 : CoreCert :=
  ⟨4, [0, 5, 6, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (5, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_41_ok : coreOK (setting 89 250 16) start finish core2_41 = true := by
  apply direct_ok <;> decide +kernel

def core2_42 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 12 (some (9, 1))), (9, .symmetric 4 (some (3, 1))), (12, .packing (some (3, 1))), (14, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_42_ok : coreOK (setting 89 250 16) start finish core2_42 = true := by
  apply direct_ok <;> decide +kernel

def core2_43 : CoreCert :=
  ⟨4, [0, 5, 8, 11, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (2, 1))), (8, .packing none), (11, .packing (some (4, 1))), (13, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_43_ok : coreOK (setting 89 250 16) start finish core2_43 = true := by
  apply direct_ok <;> decide +kernel

def core2_44 : CoreCert :=
  ⟨4, [0, 7, 8, 9, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing none), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_44_ok : coreOK (setting 89 250 16) start finish core2_44 = true := by
  apply direct_ok <;> decide +kernel

def core2_45 : CoreCert :=
  ⟨8, [0, 1, 2, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (9, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_45_ok : coreOK (setting 89 250 16) start finish core2_45 = true := by
  apply direct_ok <;> decide +kernel

def core2_46 : CoreCert :=
  ⟨8, [0, 1, 2, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_46_ok : coreOK (setting 89 250 16) start finish core2_46 = true := by
  apply direct_ok <;> decide +kernel

def core2_47 : CoreCert :=
  ⟨8, [0, 1, 2, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 8 (some (6, 1))), (2, .symmetric 4 (some (3, 1))), (3, .packing (some (2, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core2_47_ok : coreOK (setting 89 250 16) start finish core2_47 = true := by
  apply direct_ok <;> decide +kernel

def core2_48 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 10], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_48_ok : coreOK (setting 89 250 16) start finish core2_48 = true := by
  apply direct_ok <;> decide +kernel

def core2_49 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_49_ok : coreOK (setting 89 250 16) start finish core2_49 = true := by
  apply direct_ok <;> decide +kernel

def core2_50 : CoreCert :=
  ⟨8, [0, 1, 3, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_50_ok : coreOK (setting 89 250 16) start finish core2_50 = true := by
  apply direct_ok <;> decide +kernel

def core2_51 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_51_ok : coreOK (setting 89 250 16) start finish core2_51 = true := by
  apply direct_ok <;> decide +kernel

def core2_52 : CoreCert :=
  ⟨8, [0, 1, 3, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_52_ok : coreOK (setting 89 250 16) start finish core2_52 = true := by
  apply direct_ok <;> decide +kernel

def core2_53 : CoreCert :=
  ⟨8, [0, 1, 3, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_53_ok : coreOK (setting 89 250 16) start finish core2_53 = true := by
  apply direct_ok <;> decide +kernel

def core2_54 : CoreCert :=
  ⟨8, [0, 1, 3, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core2_54_ok : coreOK (setting 89 250 16) start finish core2_54 = true := by
  apply direct_ok <;> decide +kernel

def core2_55 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_55_ok : coreOK (setting 89 250 16) start finish core2_55 = true := by
  apply direct_ok <;> decide +kernel

def core2_56 : CoreCert :=
  ⟨8, [0, 1, 5, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .packing (some (2, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .packing (some (2, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_56_ok : coreOK (setting 89 250 16) start finish core2_56 = true := by
  apply direct_ok <;> decide +kernel

def core2_57 : CoreCert :=
  ⟨8, [0, 1, 5, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_57_ok : coreOK (setting 89 250 16) start finish core2_57 = true := by
  apply direct_ok <;> decide +kernel

def core2_58 : CoreCert :=
  ⟨8, [0, 1, 5, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (11, .packing (some (2, 2))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_58_ok : coreOK (setting 89 250 16) start finish core2_58 = true := by
  apply direct_ok <;> decide +kernel

def core2_59 : CoreCert :=
  ⟨8, [0, 1, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (3, 1))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_59_ok : coreOK (setting 89 250 16) start finish core2_59 = true := by
  apply direct_ok <;> decide +kernel

def core2_60 : CoreCert :=
  ⟨8, [0, 1, 9, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_60_ok : coreOK (setting 89 250 16) start finish core2_60 = true := by
  apply direct_ok <;> decide +kernel

def core2_61 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .symmetric 8 (some (6, 1))), (11, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_61_ok : coreOK (setting 89 250 16) start finish core2_61 = true := by
  apply direct_ok <;> decide +kernel

def core2_62 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_62_ok : coreOK (setting 89 250 16) start finish core2_62 = true := by
  apply direct_ok <;> decide +kernel

def core2_63 : CoreCert :=
  ⟨8, [0, 2, 5, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .symmetric 8 (some (6, 1))), (7, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_63_ok : coreOK (setting 89 250 16) start finish core2_63 = true := by
  apply direct_ok <;> decide +kernel

def core2_64 : CoreCert :=
  ⟨8, [0, 2, 5, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_64_ok : coreOK (setting 89 250 16) start finish core2_64 = true := by
  apply direct_ok <;> decide +kernel

def core2_65 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 1))), (7, .symmetric 8 (some (6, 1))), (9, .symmetric 8 (some (6, 1))), (11, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_65_ok : coreOK (setting 89 250 16) start finish core2_65 = true := by
  apply direct_ok <;> decide +kernel

def core2_66 : CoreCert :=
  ⟨8, [0, 3, 6, 7, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (2, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_66_ok : coreOK (setting 89 250 16) start finish core2_66 = true := by
  apply direct_ok <;> decide +kernel

def core2_67 : CoreCert :=
  ⟨8, [0, 3, 6, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 1))), (9, .packing (some (2, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core2_67_ok : coreOK (setting 89 250 16) start finish core2_67 = true := by
  apply direct_ok <;> decide +kernel

def core2_68 : CoreCert :=
  ⟨8, [0, 3, 6, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (3, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (9, .packing (some (2, 1))), (11, .symmetric 8 (some (6, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_68_ok : coreOK (setting 89 250 16) start finish core2_68 = true := by
  apply direct_ok <;> decide +kernel

def core2_69 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_69_ok : coreOK (setting 89 250 16) start finish core2_69 = true := by
  apply direct_ok <;> decide +kernel

def core2_70 : CoreCert :=
  ⟨8, [0, 3, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_70_ok : coreOK (setting 89 250 16) start finish core2_70 = true := by
  apply direct_ok <;> decide +kernel

def core2_71 : CoreCert :=
  ⟨8, [0, 3, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .packing (some (2, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_71_ok : coreOK (setting 89 250 16) start finish core2_71 = true := by
  apply direct_ok <;> decide +kernel

def core2_72 : CoreCert :=
  ⟨8, [0, 3, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_72_ok : coreOK (setting 89 250 16) start finish core2_72 = true := by
  apply direct_ok <;> decide +kernel

def core2_73 : CoreCert :=
  ⟨8, [0, 3, 9, 10, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (2, 1))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (13, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core2_73_ok : coreOK (setting 89 250 16) start finish core2_73 = true := by
  apply direct_ok <;> decide +kernel

def core2_74 : CoreCert :=
  ⟨8, [0, 3, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (2, 2))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_74_ok : coreOK (setting 89 250 16) start finish core2_74 = true := by
  apply direct_ok <;> decide +kernel

def core2_75 : CoreCert :=
  ⟨8, [0, 5, 6, 7, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_75_ok : coreOK (setting 89 250 16) start finish core2_75 = true := by
  apply direct_ok <;> decide +kernel

def core2_76 : CoreCert :=
  ⟨8, [0, 5, 6, 10, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .symmetric 8 (some (6, 1))), (6, .symmetric 4 (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (6, 1))), (15, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_76_ok : coreOK (setting 89 250 16) start finish core2_76 = true := by
  apply direct_ok <;> decide +kernel

def core2_77 : CoreCert :=
  ⟨8, [0, 5, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 1))), (5, .packing (some (2, 2))), (6, .symmetric 4 (some (3, 1))), (11, .symmetric 8 (some (6, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_77_ok : coreOK (setting 89 250 16) start finish core2_77 = true := by
  apply direct_ok <;> decide +kernel

def core2_78 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_78_ok : coreOK (setting 89 250 16) start finish core2_78 = true := by
  apply direct_ok <;> decide +kernel

def core2_79 : CoreCert :=
  ⟨8, [0, 5, 7, 9, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (3, 1))), (13, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_79_ok : coreOK (setting 89 250 16) start finish core2_79 = true := by
  apply direct_ok <;> decide +kernel

def core2_80 : CoreCert :=
  ⟨8, [0, 5, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_80_ok : coreOK (setting 89 250 16) start finish core2_80 = true := by
  apply direct_ok <;> decide +kernel

def core2_81 : CoreCert :=
  ⟨8, [0, 5, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_81_ok : coreOK (setting 89 250 16) start finish core2_81 = true := by
  apply direct_ok <;> decide +kernel

def core2_82 : CoreCert :=
  ⟨8, [0, 6, 7, 13, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(6, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (13, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_82_ok : coreOK (setting 89 250 16) start finish core2_82 = true := by
  apply direct_ok <;> decide +kernel

def core2_83 : CoreCert :=
  ⟨8, [0, 6, 7, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (6, .symmetric 4 (some (3, 1))), (7, .symmetric 8 (some (6, 1))), (13, .packing (some (2, 1))), (14, .symmetric 4 (some (3, 1))), (15, .symmetric 8 (some (6, 1)))], none, 1, false⟩]]⟩

private theorem core2_83_ok : coreOK (setting 89 250 16) start finish core2_83 = true := by
  apply direct_ok <;> decide +kernel

def core2_84 : CoreCert :=
  ⟨8, [0, 7, 9, 11, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 1))), (7, .symmetric 8 (some (6, 1))), (9, .packing (some (2, 2))), (11, .packing (some (3, 1))), (14, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_84_ok : coreOK (setting 89 250 16) start finish core2_84 = true := by
  apply direct_ok <;> decide +kernel

def core2_85 : CoreCert :=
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

private theorem core2_85_ok : coreOK (setting 89 250 17) start finish core2_85 = true := by decide +kernel

def core2_86 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (5, 1))), (16, .symmetric 13 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core2_86_ok : coreOK (setting 89 250 17) start finish core2_86 = true := by
  apply direct_ok <;> decide +kernel

def core2_87 : CoreCert :=
  ⟨7, [0, 1, 2, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 5 (some (4, 1))), (16, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core2_87_ok : coreOK (setting 89 250 17) start finish core2_87 = true := by
  apply direct_ok <;> decide +kernel

def core2_88 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_88_ok : coreOK (setting 89 250 17) start finish core2_88 = true := by
  apply direct_ok <;> decide +kernel

def core2_89 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (9, 1))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_89_ok : coreOK (setting 89 250 17) start finish core2_89 = true := by
  apply direct_ok <;> decide +kernel

def core2_90 : CoreCert :=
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

private theorem core2_90_ok : coreOK (setting 89 250 17) start finish core2_90 = true := by decide +kernel

def core2_91 : CoreCert :=
  ⟨6, [0, 1, 9, 10, 11, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (1, 3))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_91_ok : coreOK (setting 89 250 18) start finish core2_91 = true := by
  apply direct_ok <;> decide +kernel

def core2_92 : CoreCert :=
  ⟨6, [0, 4, 5, 9, 13, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (9, .packing (some (1, 3))), (13, .packing (some (2, 2))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_92_ok : coreOK (setting 89 250 18) start finish core2_92 = true := by
  apply direct_ok <;> decide +kernel

def core2_93 : CoreCert :=
  ⟨6, [0, 5, 7, 9, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_93_ok : coreOK (setting 89 250 18) start finish core2_93 = true := by
  apply direct_ok <;> decide +kernel

def core2_94 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 6], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_94_ok : coreOK (setting 89 250 19) start finish core2_94 = true := by
  apply direct_ok <;> decide +kernel

def core2_95 : CoreCert :=
  ⟨1, [0, 2, 3, 4, 5, 7], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_95_ok : coreOK (setting 89 250 19) start finish core2_95 = true := by
  apply direct_ok <;> decide +kernel

def core2_96 : CoreCert :=
  ⟨1, [0, 2, 3, 5, 8, 11], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (11, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_96_ok : coreOK (setting 89 250 19) start finish core2_96 = true := by
  apply direct_ok <;> decide +kernel

def core2_97 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_97_ok : coreOK (setting 89 250 19) start finish core2_97 = true := by
  apply direct_ok <;> decide +kernel

def core2_98 : CoreCert :=
  ⟨1, [0, 2, 4, 6, 15, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (1, 3))), (4, .packing (some (2, 2))), (6, .packing (some (3, 1))), (11, .packing (some (2, 1))), (13, .packing (some (3, 1))), (15, .packing (some (4, 1))), (17, .symmetric 9 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core2_98_ok : coreOK (setting 89 250 19) start finish core2_98 = true := by
  apply direct_ok <;> decide +kernel

def core2_99 : CoreCert :=
  ⟨1, [0, 2, 5, 7, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (7, .symmetric 11 (some (8, 1))), (9, .packing (some (2, 1))), (12, .symmetric 8 (some (6, 1))), (14, .packing (some (4, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_99_ok : coreOK (setting 89 250 19) start finish core2_99 = true := by
  apply direct_ok <;> decide +kernel

def core2_100 : CoreCert :=
  ⟨1, [0, 2, 7, 8, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (8, .packing (some (3, 1))), (14, .packing (some (2, 2))), (15, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_100_ok : coreOK (setting 89 250 19) start finish core2_100 = true := by
  apply direct_ok <;> decide +kernel

def core2_101 : CoreCert :=
  ⟨1, [0, 2, 7, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (2, 1))), (12, .packing (some (2, 2))), (14, .packing (some (4, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_101_ok : coreOK (setting 89 250 19) start finish core2_101 = true := by
  apply direct_ok <;> decide +kernel

def core2_102 : CoreCert :=
  ⟨1, [0, 3, 4, 7, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 5 (some (4, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 1))), (11, .symmetric 7 (some (5, 1))), (15, .symmetric 14 (some (10, 1))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_102_ok : coreOK (setting 89 250 19) start finish core2_102 = true := by
  apply direct_ok <;> decide +kernel

def core2_103 : CoreCert :=
  ⟨1, [0, 3, 5, 8, 11, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 1))), (3, .packing (some (3, 1))), (5, .symmetric 4 (some (3, 1))), (8, .symmetric 12 (some (9, 1))), (11, .symmetric 7 (some (5, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_103_ok : coreOK (setting 89 250 19) start finish core2_103 = true := by
  apply direct_ok <;> decide +kernel

def core2_104 : CoreCert :=
  ⟨1, [0, 3, 6, 9, 12, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (5, 1))), (9, .packing (some (3, 1))), (10, .packing (some (2, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (16, .symmetric 6 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_104_ok : coreOK (setting 89 250 19) start finish core2_104 = true := by
  apply direct_ok <;> decide +kernel

def core2_105 : CoreCert :=
  ⟨1, [0, 3, 7, 8, 11, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (11, .symmetric 7 (some (5, 1))), (15, .packing (some (1, 3))), (18, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_105_ok : coreOK (setting 89 250 19) start finish core2_105 = true := by
  apply direct_ok <;> decide +kernel

def core2_106 : CoreCert :=
  ⟨1, [0, 4, 5, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 1))), (9, .packing (some (6, 1))), (13, .packing (some (3, 1))), (14, .symmetric 15 (some (11, 1))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_106_ok : coreOK (setting 89 250 19) start finish core2_106 = true := by
  apply direct_ok <;> decide +kernel

def core2_107 : CoreCert :=
  ⟨1, [0, 4, 7, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 5 (some (4, 1))), (7, .packing (some (3, 1))), (8, .packing (some (2, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_107_ok : coreOK (setting 89 250 19) start finish core2_107 = true := by
  apply direct_ok <;> decide +kernel

def core2_108 : CoreCert :=
  ⟨1, [0, 5, 6, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (6, .packing (some (1, 3))), (7, .packing (some (2, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (3, 1))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_108_ok : coreOK (setting 89 250 19) start finish core2_108 = true := by
  apply direct_ok <;> decide +kernel

def core2_109 : CoreCert :=
  ⟨1, [0, 5, 7, 9, 12, 14], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .symmetric 8 (some (1, 3))), (14, .packing (some (5, 1))), (17, .packing (some (2, 1)))], none, 1, false⟩]]⟩

private theorem core2_109_ok : coreOK (setting 89 250 19) start finish core2_109 = true := by
  apply direct_ok <;> decide +kernel

def core2_110 : CoreCert :=
  ⟨1, [0, 5, 7, 11, 12, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_110_ok : coreOK (setting 89 250 19) start finish core2_110 = true := by
  apply direct_ok <;> decide +kernel

def core2_111 : CoreCert :=
  ⟨1, [0, 5, 8, 9, 14, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .symmetric 4 (some (3, 1))), (8, .packing (some (2, 2))), (9, .packing (some (1, 3))), (14, .packing (some (3, 2))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_111_ok : coreOK (setting 89 250 19) start finish core2_111 = true := by
  apply direct_ok <;> decide +kernel

def core2_112 : CoreCert :=
  ⟨1, [0, 7, 8, 9, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (4, 1))), (9, .packing (some (2, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 1))), (17, .packing (some (3, 1))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_112_ok : coreOK (setting 89 250 19) start finish core2_112 = true := by
  apply direct_ok <;> decide +kernel

def core2_113 : CoreCert :=
  ⟨1, [0, 7, 8, 11, 15, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (11, .packing (some (2, 2))), (15, .packing (some (1, 3))), (18, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_113_ok : coreOK (setting 89 250 19) start finish core2_113 = true := by
  apply direct_ok <;> decide +kernel

def core2_114 : CoreCert :=
  ⟨1, [0, 7, 9, 12, 14, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 2))), (9, .packing (some (3, 1))), (12, .packing (some (2, 2))), (14, .packing (some (5, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_114_ok : coreOK (setting 89 250 19) start finish core2_114 = true := by
  apply direct_ok <;> decide +kernel

def core2_115 : CoreCert :=
  ⟨1, [0, 8, 9, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (5, 1))), (9, .packing (some (1, 3))), (10, .packing (some (2, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_115_ok : coreOK (setting 89 250 19) start finish core2_115 = true := by
  apply direct_ok <;> decide +kernel

def core2_116 : CoreCert :=
  ⟨1, [0, 12, 14, 16, 17, 18], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(12, .packing (some (2, 2))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_116_ok : coreOK (setting 89 250 19) start finish core2_116 = true := by
  apply direct_ok <;> decide +kernel

def core2_117 : CoreCert :=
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

private theorem core2_117_ok : coreOK (setting 89 250 19) start finish core2_117 = true := by decide +kernel

def core2_118 : CoreCert :=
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
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(16, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .symmetric 11 (some (8, 1))), (22, .packing (some (1, 3)))], (some ⟨[16, 16, 20], false, 1⟩), 2, true⟩]]⟩

private theorem core2_118_ok : coreOK (setting 89 250 23) start finish core2_118 = true := by decide +kernel

def core2_119 : CoreCert :=
  ⟨4, [0, 1, 17, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .packing (some (4, 1))), (20, .packing (some (5, 1))), (21, .packing (some (7, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_119_ok : coreOK (setting 89 250 23) start finish core2_119 = true := by
  apply direct_ok <;> decide +kernel

def core2_120 : CoreCert :=
  ⟨7, [0, 1, 2, 18, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (18, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (20, .packing (some (4, 1))), (21, .symmetric 8 (some (6, 1))), (22, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_120_ok : coreOK (setting 89 250 23) start finish core2_120 = true := by
  apply direct_ok <;> decide +kernel

def core2_121 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 19, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (7, 1))), (2, .symmetric 5 (some (4, 1))), (3, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .packing (some (5, 1))), (22, .symmetric 13 (some (9, 1)))], none, 1, false⟩]]⟩

private theorem core2_121_ok : coreOK (setting 89 250 23) start finish core2_121 = true := by
  apply direct_ok <;> decide +kernel

def core2_122 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 20, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 13 (some (9, 1))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (20, .packing (some (3, 1))), (21, .symmetric 5 (some (4, 1))), (22, .symmetric 10 (some (7, 1)))], none, 1, false⟩]]⟩

private theorem core2_122_ok : coreOK (setting 89 250 23) start finish core2_122 = true := by
  apply direct_ok <;> decide +kernel

def core2_123 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 21, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .symmetric 8 (some (6, 1))), (3, .packing (some (4, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_123_ok : coreOK (setting 89 250 23) start finish core2_123 = true := by
  apply direct_ok <;> decide +kernel

def core2_124 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (7, 1))), (3, .packing (some (5, 1))), (4, .packing (some (4, 1))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_124_ok : coreOK (setting 89 250 23) start finish core2_124 = true := by
  apply direct_ok <;> decide +kernel

def core2_125 : CoreCert :=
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

private theorem core2_125_ok : coreOK (setting 89 250 23) start finish core2_125 = true := by decide +kernel

def core2_126 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_126_ok : coreOK (setting 89 250 24) start finish core2_126 = true := by
  apply direct_ok <;> decide +kernel

def core2_127 : CoreCert :=
  ⟨12, [0, 2, 7, 9, 14, 16, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (2, 2))), (16, .packing (some (2, 2))), (19, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_127_ok : coreOK (setting 89 250 24) start finish core2_127 = true := by
  apply direct_ok <;> decide +kernel

def core2_128 : CoreCert :=
  ⟨12, [0, 3, 5, 8, 10, 15, 17, 22], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (8, .packing (some (2, 2))), (10, .packing (some (2, 2))), (15, .symmetric 4 (some (3, 1))), (17, .packing (some (1, 3))), (22, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_128_ok : coreOK (setting 89 250 24) start finish core2_128 = true := by
  apply direct_ok <;> decide +kernel

def core2_129 : CoreCert :=
  ⟨12, [0, 8, 9, 10, 11, 21, 22, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(8, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (11, .packing (some (1, 3))), (21, .symmetric 4 (some (3, 1))), (22, .packing (some (2, 2))), (23, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_129_ok : coreOK (setting 89 250 24) start finish core2_129 = true := by
  apply direct_ok <;> decide +kernel

def core2_130 : CoreCert :=
  ⟨2, [0, 3, 5, 7, 10, 12, 17, 19, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (5, 1))), (7, .symmetric 4 (some (3, 1))), (10, .packing (some (3, 1))), (12, .packing (some (4, 2))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (24, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_130_ok : coreOK (setting 89 250 26) start finish core2_130 = true := by
  apply direct_ok <;> decide +kernel

def core2_131 : CoreCert :=
  ⟨4, [0, 1, 11, 12, 13, 14, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 2))), (13, .packing (some (1, 3))), (14, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (2, 2))), (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core2_131_ok : coreOK (setting 89 250 26) start finish core2_131 = true := by
  apply direct_ok <;> decide +kernel

def core2_132 : CoreCert :=
  ⟨6, [0, 1, 11, 12, 13, 14, 15, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .symmetric 7 (some (5, 1))), (13, .packing (some (1, 3))), (14, .packing (some (2, 2))), (15, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_132_ok : coreOK (setting 89 250 26) start finish core2_132 = true := by
  apply direct_ok <;> decide +kernel

def core2_133 : CoreCert :=
  ⟨8, [0, 2, 5, 7, 9, 12, 14, 19, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (12, .symmetric 5 (some (2, 2))), (14, .packing (some (3, 2))), (19, .symmetric 10 (some (4, 2))), (21, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_133_ok : coreOK (setting 89 250 26) start finish core2_133 = true := by
  apply direct_ok <;> decide +kernel

def core2_134 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 13, 14, 15, 16, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (13, .packing (some (1, 3))), (14, .symmetric 10 (some (4, 2))), (15, .packing (some (2, 2))), (16, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_134_ok : coreOK (setting 89 250 26) start finish core2_134 = true := by
  apply direct_ok <;> decide +kernel

def core2_135 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 13, 14, 15, 16, 17], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (4, 2))), (15, .packing (some (2, 2))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_135_ok : coreOK (setting 89 250 26) start finish core2_135 = true := by
  apply direct_ok <;> decide +kernel

def core2_136 : CoreCert :=
  ⟨14, [0, 9, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (12, .packing (some (4, 2))), (13, .packing (some (1, 3))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (2, 2))), (25, .packing (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core2_136_ok : coreOK (setting 89 250 26) start finish core2_136 = true := by
  apply direct_ok <;> decide +kernel

def core2_137 : CoreCert :=
  ⟨16, [0, 1, 10, 11, 12, 13, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (2, 2))), (12, .symmetric 10 (some (4, 2))), (13, .packing (some (1, 3))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core2_137_ok : coreOK (setting 89 250 26) start finish core2_137 = true := by
  apply direct_ok <;> decide +kernel

def core2_138 : CoreCert :=
  ⟨18, [0, 5, 7, 12, 14, 17, 19, 21, 24], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (2, 2))), (7, .symmetric 10 (some (4, 2))), (12, .packing (some (3, 2))), (14, .symmetric 5 (some (2, 2))), (17, .packing (some (3, 1))), (19, .packing (some (1, 3))), (21, .packing (some (3, 1))), (24, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_138_ok : coreOK (setting 89 250 26) start finish core2_138 = true := by
  apply direct_ok <;> decide +kernel

def core2_139 : CoreCert :=
  ⟨20, [0, 1, 2, 11, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (2, 2))), (13, .packing (some (1, 3))), (14, .symmetric 7 (some (5, 1))), (15, .packing (some (3, 1))), (25, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_139_ok : coreOK (setting 89 250 26) start finish core2_139 = true := by
  apply direct_ok <;> decide +kernel

def core2_140 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 12, 13, 14, 15, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (4, 2))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (14, .packing (some (3, 2))), (15, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_140_ok : coreOK (setting 89 250 26) start finish core2_140 = true := by
  apply direct_ok <;> decide +kernel

def core2_141 : CoreCert :=
  ⟨24, [0, 2, 7, 9, 14, 16, 19, 21, 23], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (1, 3))), (9, .packing (some (3, 1))), (14, .packing (some (4, 2))), (16, .packing (some (3, 1))), (19, .symmetric 4 (some (3, 1))), (21, .packing (some (5, 1))), (23, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_141_ok : coreOK (setting 89 250 26) start finish core2_141 = true := by
  apply direct_ok <;> decide +kernel

def core2_142 : CoreCert :=
  ⟨1, [0, 20, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(20, .packing (some (3, 1))), (21, .packing (some (3, 1))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (24, .packing (some (2, 2))), (25, .symmetric 7 (some (5, 1))), (26, .packing (some (4, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_142_ok : coreOK (setting 89 250 29) start finish core2_142 = true := by
  apply direct_ok <;> decide +kernel

def core2_143 : CoreCert :=
  ⟨4, [0, 1, 21, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .symmetric 5 (some (2, 2))), (25, .packing (some (5, 1))), (26, .packing (some (3, 2))), (27, .packing (some (1, 3))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_143_ok : coreOK (setting 89 250 29) start finish core2_143 = true := by
  apply direct_ok <;> decide +kernel

def core2_144 : CoreCert :=
  ⟨7, [0, 1, 2, 22, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_144_ok : coreOK (setting 89 250 29) start finish core2_144 = true := by
  apply direct_ok <;> decide +kernel

def core2_145 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 23, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 10 (some (4, 2))), (2, .symmetric 5 (some (2, 2))), (3, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (5, 1))), (27, .packing (some (4, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_145_ok : coreOK (setting 89 250 29) start finish core2_145 = true := by
  apply direct_ok <;> decide +kernel

def core2_146 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 24, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (3, 2))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_146_ok : coreOK (setting 89 250 29) start finish core2_146 = true := by
  apply direct_ok <;> decide +kernel

def core2_147 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 25, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (25, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .packing (some (5, 1))), (28, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_147_ok : coreOK (setting 89 250 29) start finish core2_147 = true := by
  apply direct_ok <;> decide +kernel

def core2_148 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 26, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (26, .packing (some (3, 1))), (27, .symmetric 5 (some (2, 2))), (28, .symmetric 10 (some (4, 2)))], none, 1, false⟩]]⟩

private theorem core2_148_ok : coreOK (setting 89 250 29) start finish core2_148 = true := by
  apply direct_ok <;> decide +kernel

def core2_149 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (4, 2))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_149_ok : coreOK (setting 89 250 29) start finish core2_149 = true := by
  apply direct_ok <;> decide +kernel

def core2_150 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .symmetric 5 (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_150_ok : coreOK (setting 89 250 29) start finish core2_150 = true := by
  apply direct_ok <;> decide +kernel

def core2_151 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (4, 2))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_151_ok : coreOK (setting 89 250 29) start finish core2_151 = true := by
  apply direct_ok <;> decide +kernel

def core2_152 : CoreCert :=
  ⟨4, [0, 1, 5, 6, 11, 16, 17, 21, 22, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (6, .packing (some (2, 2))), (11, .packing (some (4, 2))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (22, .packing (some (2, 2))), (27, .packing (some (4, 2))), (28, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_152_ok : coreOK (setting 89 250 32) start finish core2_152 = true := by
  apply direct_ok <;> decide +kernel

def core2_153 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 10, 14, 15, 19, 23, 24, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (4, 2))), (9, .symmetric 4 (some (3, 1))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (15, .packing (some (3, 1))), (19, .packing (some (2, 2))), (23, .packing (some (1, 3))), (24, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core2_153_ok : coreOK (setting 89 250 32) start finish core2_153 = true := by
  apply direct_ok <;> decide +kernel

def core2_154 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 16, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_154_ok : coreOK (setting 89 250 32) start finish core2_154 = true := by
  apply direct_ok <;> decide +kernel

def core2_155 : CoreCert :=
  ⟨4, [0, 1, 5, 9, 13, 17, 21, 24, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_155_ok : coreOK (setting 89 250 32) start finish core2_155 = true := by
  apply direct_ok <;> decide +kernel

def core2_156 : CoreCert :=
  ⟨4, [0, 1, 13, 14, 15, 16, 17, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (16, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_156_ok : coreOK (setting 89 250 32) start finish core2_156 = true := by
  apply direct_ok <;> decide +kernel

def core2_157 : CoreCert :=
  ⟨4, [0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (26, .packing (some (2, 2))), (27, .packing (some (2, 2))), (28, .symmetric 7 (some (3, 2))), (29, .packing (some (4, 2))), (30, .packing (some (1, 3))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_157_ok : coreOK (setting 89 250 32) start finish core2_157 = true := by
  apply direct_ok <;> decide +kernel

def core2_158 : CoreCert :=
  ⟨4, [0, 3, 6, 9, 13, 16, 19, 22, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (4, 2))), (6, .packing (some (2, 2))), (9, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (4, 2))), (22, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_158_ok : coreOK (setting 89 250 32) start finish core2_158 = true := by
  apply direct_ok <;> decide +kernel

def core2_159 : CoreCert :=
  ⟨4, [0, 3, 7, 10, 14, 17, 21, 24, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (2, 2))), (7, .packing (some (1, 3))), (10, .packing (some (2, 2))), (14, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (21, .packing (some (4, 2))), (24, .packing (some (3, 1))), (25, .symmetric 4 (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_159_ok : coreOK (setting 89 250 32) start finish core2_159 = true := by
  apply direct_ok <;> decide +kernel

def core2_160 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 16, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (1, 3))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_160_ok : coreOK (setting 89 250 32) start finish core2_160 = true := by
  apply direct_ok <;> decide +kernel

def core2_161 : CoreCert :=
  ⟨4, [0, 3, 7, 11, 15, 19, 23, 24, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 7 (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_161_ok : coreOK (setting 89 250 32) start finish core2_161 = true := by
  apply direct_ok <;> decide +kernel

def core2_162 : CoreCert :=
  ⟨4, [0, 5, 7, 9, 14, 16, 21, 23, 25, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (1, 3))), (9, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (16, .packing (some (1, 3))), (21, .packing (some (3, 1))), (23, .packing (some (1, 3))), (25, .symmetric 4 (some (3, 1))), (28, .packing (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core2_162_ok : coreOK (setting 89 250 32) start finish core2_162 = true := by
  apply direct_ok <;> decide +kernel

def core2_163 : CoreCert :=
  ⟨4, [0, 7, 9, 11, 13, 15, 17, 24, 26, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(7, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (2, 2))), (13, .packing (some (4, 2))), (15, .packing (some (1, 3))), (17, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (26, .packing (some (2, 2))), (28, .symmetric 7 (some (3, 2))), (30, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_163_ok : coreOK (setting 89 250 32) start finish core2_163 = true := by
  apply direct_ok <;> decide +kernel

def core2_164 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 17, 18, 19, 20, 21], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (17, .packing (some (1, 3))), (18, .packing (some (3, 2))), (19, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_164_ok : coreOK (setting 89 250 32) start finish core2_164 = true := by
  apply direct_ok <;> decide +kernel

def core2_165 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_165_ok : coreOK (setting 89 250 32) start finish core2_165 = true := by
  apply direct_ok <;> decide +kernel

def core2_166 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_166_ok : coreOK (setting 89 250 32) start finish core2_166 = true := by
  apply direct_ok <;> decide +kernel

def core2_167 : CoreCert :=
  ⟨16, [0, 1, 4, 5, 9, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_167_ok : coreOK (setting 89 250 32) start finish core2_167 = true := by
  apply direct_ok <;> decide +kernel

def core2_168 : CoreCert :=
  ⟨16, [0, 1, 4, 7, 10, 13, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (2, 2))), (10, .packing (some (3, 2))), (13, .packing (some (1, 3))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_168_ok : coreOK (setting 89 250 32) start finish core2_168 = true := by
  apply direct_ok <;> decide +kernel

def core2_169 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 20, 21, 25, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_169_ok : coreOK (setting 89 250 32) start finish core2_169 = true := by
  apply direct_ok <;> decide +kernel

def core2_170 : CoreCert :=
  ⟨16, [0, 1, 5, 9, 12, 13, 17, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (5, .packing (some (3, 1))), (9, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (3, 1))), (17, .packing (some (3, 1))), (21, .packing (some (3, 1))), (25, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_170_ok : coreOK (setting 89 250 32) start finish core2_170 = true := by
  apply direct_ok <;> decide +kernel

def core2_171 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 11, 12, 17, 22, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (6, .packing (some (3, 2))), (7, .packing (some (3, 1))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (27, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_171_ok : coreOK (setting 89 250 32) start finish core2_171 = true := by
  apply direct_ok <;> decide +kernel

def core2_172 : CoreCert :=
  ⟨16, [0, 1, 6, 7, 12, 13, 19, 20, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (6, .packing (some (3, 2))), (7, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (2, 2))), (26, .packing (some (3, 2))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_172_ok : coreOK (setting 89 250 32) start finish core2_172 = true := by
  apply direct_ok <;> decide +kernel

def core2_173 : CoreCert :=
  ⟨16, [0, 1, 9, 10, 11, 12, 20, 21, 22, 23, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (11, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (22, .packing (some (3, 2))), (23, .packing (some (3, 1))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_173_ok : coreOK (setting 89 250 32) start finish core2_173 = true := by
  apply direct_ok <;> decide +kernel

def core2_174 : CoreCert :=
  ⟨16, [0, 2, 4, 9, 11, 13, 18, 20, 25, 27, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .symmetric 4 (some (3, 1))), (25, .packing (some (1, 3))), (27, .packing (some (2, 2))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_174_ok : coreOK (setting 89 250 32) start finish core2_174 = true := by
  apply direct_ok <;> decide +kernel

def core2_175 : CoreCert :=
  ⟨16, [0, 2, 4, 11, 13, 15, 17, 19, 21, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (13, .packing (some (2, 2))), (15, .packing (some (1, 3))), (17, .packing (some (1, 3))), (19, .packing (some (2, 2))), (21, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core2_175_ok : coreOK (setting 89 250 32) start finish core2_175 = true := by
  apply direct_ok <;> decide +kernel

def core2_176 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 14, 18, 21, 25, 28, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (1, 3))), (11, .packing (some (2, 2))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (21, .packing (some (2, 2))), (25, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_176_ok : coreOK (setting 89 250 32) start finish core2_176 = true := by
  apply direct_ok <;> decide +kernel

def core2_177 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_177_ok : coreOK (setting 89 250 32) start finish core2_177 = true := by
  apply direct_ok <;> decide +kernel

def core2_178 : CoreCert :=
  ⟨16, [0, 3, 4, 7, 11, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (4, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_178_ok : coreOK (setting 89 250 32) start finish core2_178 = true := by
  apply direct_ok <;> decide +kernel

def core2_179 : CoreCert :=
  ⟨16, [0, 3, 5, 7, 12, 14, 19, 21, 23, 28, 30], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (5, .packing (some (2, 2))), (7, .packing (some (1, 3))), (12, .symmetric 4 (some (3, 1))), (14, .packing (some (3, 2))), (19, .packing (some (3, 1))), (21, .packing (some (2, 2))), (23, .packing (some (1, 3))), (28, .symmetric 4 (some (3, 1))), (30, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core2_179_ok : coreOK (setting 89 250 32) start finish core2_179 = true := by
  apply direct_ok <;> decide +kernel

def core2_180 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 17, 20, 23, 26, 29], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (17, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (2, 2))), (26, .packing (some (3, 2))), (29, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_180_ok : coreOK (setting 89 250 32) start finish core2_180 = true := by
  apply direct_ok <;> decide +kernel

def core2_181 : CoreCert :=
  ⟨16, [0, 3, 6, 9, 12, 15, 19, 22, 25, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (1, 3))), (6, .packing (some (3, 2))), (9, .packing (some (2, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (1, 3))), (22, .packing (some (3, 2))), (25, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_181_ok : coreOK (setting 89 250 32) start finish core2_181 = true := by
  apply direct_ok <;> decide +kernel

def core2_182 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 20, 23, 27, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (20, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_182_ok : coreOK (setting 89 250 32) start finish core2_182 = true := by
  apply direct_ok <;> decide +kernel

def core2_183 : CoreCert :=
  ⟨16, [0, 3, 7, 11, 12, 15, 19, 23, 27, 28, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(3, .packing (some (3, 1))), (7, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (19, .packing (some (3, 1))), (23, .packing (some (3, 1))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (31, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_183_ok : coreOK (setting 89 250 32) start finish core2_183 = true := by
  apply direct_ok <;> decide +kernel

def core2_184 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 10, 15, 20, 21, 25, 26, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (1, 3))), (9, .packing (some (3, 1))), (10, .packing (some (3, 2))), (15, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (21, .packing (some (1, 3))), (25, .packing (some (3, 1))), (26, .packing (some (3, 2))), (31, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_184_ok : coreOK (setting 89 250 32) start finish core2_184 = true := by
  apply direct_ok <;> decide +kernel

def core2_185 : CoreCert :=
  ⟨16, [0, 4, 5, 9, 13, 14, 18, 19, 23, 27, 28], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(4, .symmetric 4 (some (3, 1))), (5, .packing (some (2, 2))), (9, .packing (some (1, 3))), (13, .packing (some (3, 1))), (14, .packing (some (3, 2))), (18, .packing (some (3, 2))), (19, .packing (some (3, 1))), (23, .packing (some (1, 3))), (27, .packing (some (2, 2))), (28, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_185_ok : coreOK (setting 89 250 32) start finish core2_185 = true := by
  apply direct_ok <;> decide +kernel

def core2_186 : CoreCert :=
  ⟨16, [0, 5, 7, 10, 12, 15, 17, 20, 22, 25, 27], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (1, 3))), (7, .packing (some (3, 1))), (10, .packing (some (3, 2))), (12, .symmetric 4 (some (3, 1))), (15, .packing (some (2, 2))), (17, .packing (some (2, 2))), (20, .symmetric 4 (some (3, 1))), (22, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_186_ok : coreOK (setting 89 250 32) start finish core2_186 = true := by
  apply direct_ok <;> decide +kernel

def core2_187 : CoreCert :=
  ⟨16, [0, 11, 12, 13, 14, 15, 27, 28, 29, 30, 31], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(11, .packing (some (3, 1))), (12, .symmetric 4 (some (3, 1))), (13, .packing (some (2, 2))), (14, .packing (some (3, 2))), (15, .packing (some (1, 3))), (27, .packing (some (3, 1))), (28, .symmetric 4 (some (3, 1))), (29, .packing (some (2, 2))), (30, .packing (some (3, 2))), (31, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_187_ok : coreOK (setting 89 250 32) start finish core2_187 = true := by
  apply direct_ok <;> decide +kernel

def core2_188 : CoreCert :=
  ⟨2, [0, 5, 7, 9, 14, 16, 18, 23, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (5, 1))), (9, .packing (some (1, 3))), (14, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (23, .packing (some (3, 1))), (25, .packing (some (2, 2))), (27, .packing (some (1, 3))), (29, .symmetric 4 (some (3, 1))), (34, .packing (some (3, 1))), (36, .packing (some (3, 2)))], none, 1, false⟩]]⟩

private theorem core2_188_ok : coreOK (setting 89 250 38) start finish core2_188 = true := by
  apply direct_ok <;> decide +kernel

def core2_189 : CoreCert :=
  ⟨4, [0, 1, 15, 16, 17, 18, 19, 20, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_189_ok : coreOK (setting 89 250 38) start finish core2_189 = true := by
  apply direct_ok <;> decide +kernel

def core2_190 : CoreCert :=
  ⟨6, [0, 1, 15, 16, 17, 18, 19, 20, 21, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (2, 2))), (15, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (5, 1))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (2, 2))), (21, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_190_ok : coreOK (setting 89 250 38) start finish core2_190 = true := by
  apply direct_ok <;> decide +kernel

def core2_191 : CoreCert :=
  ⟨8, [0, 2, 7, 9, 11, 16, 18, 20, 25, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 4 (some (3, 1))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (2, 2))), (16, .packing (some (3, 1))), (18, .packing (some (1, 3))), (20, .packing (some (3, 2))), (25, .packing (some (3, 1))), (27, .packing (some (5, 1))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_191_ok : coreOK (setting 89 250 38) start finish core2_191 = true := by
  apply direct_ok <;> decide +kernel

def core2_192 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (3, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (2, 2))), (22, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_192_ok : coreOK (setting 89 250 38) start finish core2_192 = true := by
  apply direct_ok <;> decide +kernel

def core2_193 : CoreCert :=
  ⟨12, [0, 1, 2, 3, 17, 18, 19, 20, 21, 22, 23, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .symmetric 4 (some (3, 1))), (17, .packing (some (3, 1))), (18, .symmetric 7 (some (5, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (2, 2))), (22, .symmetric 4 (some (3, 1))), (23, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_193_ok : coreOK (setting 89 250 38) start finish core2_193 = true := by
  apply direct_ok <;> decide +kernel

def core2_194 : CoreCert :=
  ⟨14, [0, 2, 4, 9, 11, 13, 18, 20, 22, 27, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .symmetric 7 (some (5, 1))), (4, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (1, 3))), (13, .symmetric 4 (some (3, 1))), (18, .packing (some (2, 2))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (27, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (2, 2))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_194_ok : coreOK (setting 89 250 38) start finish core2_194 = true := by
  apply direct_ok <;> decide +kernel

def core2_195 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (3, 2))), (22, .packing (some (2, 2))), (23, .symmetric 4 (some (3, 1))), (24, .packing (some (3, 1))), (37, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_195_ok : coreOK (setting 89 250 38) start finish core2_195 = true := by
  apply direct_ok <;> decide +kernel

def core2_196 : CoreCert :=
  ⟨18, [0, 1, 2, 3, 4, 5, 19, 20, 21, 22, 23, 24, 25], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (1, 3))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (24, .packing (some (3, 1))), (25, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_196_ok : coreOK (setting 89 250 38) start finish core2_196 = true := by
  apply direct_ok <;> decide +kernel

def core2_197 : CoreCert :=
  ⟨20, [0, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (1, 3))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_197_ok : coreOK (setting 89 250 38) start finish core2_197 = true := by
  apply direct_ok <;> decide +kernel

def core2_198 : CoreCert :=
  ⟨22, [0, 1, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .symmetric 4 (some (3, 1))), (16, .packing (some (2, 2))), (17, .packing (some (3, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_198_ok : coreOK (setting 89 250 38) start finish core2_198 = true := by
  apply direct_ok <;> decide +kernel

def core2_199 : CoreCert :=
  ⟨24, [0, 5, 7, 9, 11, 16, 18, 20, 25, 27, 29, 34, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(5, .packing (some (3, 1))), (7, .packing (some (2, 2))), (9, .packing (some (1, 3))), (11, .packing (some (3, 1))), (16, .packing (some (2, 2))), (18, .packing (some (1, 3))), (20, .packing (some (2, 2))), (25, .symmetric 4 (some (3, 1))), (27, .packing (some (1, 3))), (29, .packing (some (1, 3))), (34, .packing (some (3, 1))), (36, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_199_ok : coreOK (setting 89 250 38) start finish core2_199 = true := by
  apply direct_ok <;> decide +kernel

def core2_200 : CoreCert :=
  ⟨26, [0, 1, 2, 15, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (5, 1))), (2, .packing (some (3, 1))), (15, .packing (some (3, 1))), (16, .symmetric 4 (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .symmetric 7 (some (5, 1))), (21, .packing (some (3, 1))), (35, .symmetric 4 (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_200_ok : coreOK (setting 89 250 38) start finish core2_200 = true := by
  apply direct_ok <;> decide +kernel

def core2_201 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 16, 17, 18, 19, 20, 21, 35, 36, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (16, .packing (some (3, 1))), (17, .packing (some (2, 2))), (18, .packing (some (1, 3))), (19, .packing (some (1, 3))), (20, .packing (some (3, 2))), (21, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_201_ok : coreOK (setting 89 250 38) start finish core2_201 = true := by
  apply direct_ok <;> decide +kernel

def core2_202 : CoreCert :=
  ⟨30, [0, 2, 7, 9, 11, 13, 18, 20, 22, 27, 29, 31, 36], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (2, 2))), (7, .packing (some (3, 1))), (9, .packing (some (1, 3))), (11, .packing (some (5, 1))), (13, .packing (some (3, 1))), (18, .packing (some (3, 2))), (20, .packing (some (1, 3))), (22, .packing (some (3, 1))), (27, .packing (some (2, 2))), (29, .packing (some (1, 3))), (31, .packing (some (3, 1))), (36, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_202_ok : coreOK (setting 89 250 38) start finish core2_202 = true := by
  apply direct_ok <;> decide +kernel

def core2_203 : CoreCert :=
  ⟨32, [0, 1, 2, 3, 4, 17, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (17, .packing (some (3, 1))), (18, .packing (some (2, 2))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (5, 1))), (22, .packing (some (3, 1))), (23, .packing (some (3, 1))), (37, .packing (some (2, 2)))], none, 1, false⟩]]⟩

private theorem core2_203_ok : coreOK (setting 89 250 38) start finish core2_203 = true := by
  apply direct_ok <;> decide +kernel

def core2_204 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 37], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .packing (some (3, 1))), (5, .packing (some (3, 1))), (18, .symmetric 4 (some (3, 1))), (19, .packing (some (1, 3))), (20, .packing (some (1, 3))), (21, .packing (some (5, 1))), (22, .packing (some (2, 2))), (23, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_204_ok : coreOK (setting 89 250 38) start finish core2_204 = true := by
  apply direct_ok <;> decide +kernel

def core2_205 : CoreCert :=
  ⟨36, [0, 2, 4, 9, 11, 13, 15, 20, 22, 24, 29, 31, 33], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(2, .packing (some (3, 2))), (4, .packing (some (3, 1))), (9, .symmetric 4 (some (3, 1))), (11, .packing (some (1, 3))), (13, .packing (some (2, 2))), (15, .packing (some (3, 1))), (20, .packing (some (1, 3))), (22, .packing (some (2, 2))), (24, .packing (some (3, 1))), (29, .packing (some (1, 3))), (31, .packing (some (5, 1))), (33, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_205_ok : coreOK (setting 89 250 38) start finish core2_205 = true := by
  apply direct_ok <;> decide +kernel

def core2_206 : CoreCert :=
  ⟨1, [0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(28, .packing (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .symmetric 4 (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (3, 2))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_206_ok : coreOK (setting 89 250 41) start finish core2_206 = true := by
  apply direct_ok <;> decide +kernel

def core2_207 : CoreCert :=
  ⟨4, [0, 1, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (29, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (2, 2))), (34, .packing (some (2, 2))), (35, .packing (some (5, 1))), (36, .packing (some (5, 1))), (37, .packing (some (1, 3))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_207_ok : coreOK (setting 89 250 41) start finish core2_207 = true := by
  apply direct_ok <;> decide +kernel

def core2_208 : CoreCert :=
  ⟨7, [0, 1, 2, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (30, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (2, 2))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_208_ok : coreOK (setting 89 250 41) start finish core2_208 = true := by
  apply direct_ok <;> decide +kernel

def core2_209 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (31, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (5, 1))), (37, .packing (some (3, 2))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_209_ok : coreOK (setting 89 250 41) start finish core2_209 = true := by
  apply direct_ok <;> decide +kernel

def core2_210 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 32, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .symmetric 4 (some (3, 1))), (35, .packing (some (2, 2))), (36, .packing (some (2, 2))), (37, .symmetric 7 (some (5, 1))), (38, .packing (some (1, 3))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_210_ok : coreOK (setting 89 250 41) start finish core2_210 = true := by
  apply direct_ok <;> decide +kernel

def core2_211 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 33, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (2, 2))), (37, .packing (some (5, 1))), (38, .packing (some (3, 2))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_211_ok : coreOK (setting 89 250 41) start finish core2_211 = true := by
  apply direct_ok <;> decide +kernel

def core2_212 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 34, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_212_ok : coreOK (setting 89 250 41) start finish core2_212 = true := by
  apply direct_ok <;> decide +kernel

def core2_213 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 35, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (5, 1))), (39, .packing (some (1, 3))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_213_ok : coreOK (setting 89 250 41) start finish core2_213 = true := by
  apply direct_ok <;> decide +kernel

def core2_214 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 36, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (3, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_214_ok : coreOK (setting 89 250 41) start finish core2_214 = true := by
  apply direct_ok <;> decide +kernel

def core2_215 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 37, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (5, 1))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_215_ok : coreOK (setting 89 250 41) start finish core2_215 = true := by
  apply direct_ok <;> decide +kernel

def core2_216 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 38, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_216_ok : coreOK (setting 89 250 41) start finish core2_216 = true := by
  apply direct_ok <;> decide +kernel

def core2_217 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 39, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_217_ok : coreOK (setting 89 250 41) start finish core2_217 = true := by
  apply direct_ok <;> decide +kernel

def core2_218 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 40], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (5, 1))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_218_ok : coreOK (setting 89 250 41) start finish core2_218 = true := by
  apply direct_ok <;> decide +kernel

def core2_219 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_219_ok : coreOK (setting 89 250 41) start finish core2_219 = true := by
  apply direct_ok <;> decide +kernel

def core2_220 : CoreCert :=
  ⟨1, [0, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(32, .packing (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (2, 2))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (5, 1))), (41, .packing (some (3, 2))), (42, .packing (some (1, 3))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_220_ok : coreOK (setting 89 250 47) start finish core2_220 = true := by
  apply direct_ok <;> decide +kernel

def core2_221 : CoreCert :=
  ⟨4, [0, 1, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 4 (some (3, 1))), (33, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (2, 2))), (39, .packing (some (2, 2))), (40, .packing (some (5, 1))), (41, .packing (some (5, 1))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_221_ok : coreOK (setting 89 250 47) start finish core2_221 = true := by
  apply direct_ok <;> decide +kernel

def core2_222 : CoreCert :=
  ⟨7, [0, 1, 2, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .symmetric 7 (some (5, 1))), (2, .packing (some (3, 1))), (34, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .symmetric 4 (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (5, 1))), (42, .packing (some (3, 2))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_222_ok : coreOK (setting 89 250 47) start finish core2_222 = true := by
  apply direct_ok <;> decide +kernel

def core2_223 : CoreCert :=
  ⟨10, [0, 1, 2, 3, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (2, 2))), (3, .packing (some (3, 1))), (35, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (2, 2))), (40, .packing (some (2, 2))), (41, .packing (some (5, 1))), (42, .packing (some (5, 1))), (43, .packing (some (1, 3))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_223_ok : coreOK (setting 89 250 47) start finish core2_223 = true := by
  apply direct_ok <;> decide +kernel

def core2_224 : CoreCert :=
  ⟨13, [0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (5, 1))), (3, .packing (some (3, 1))), (4, .packing (some (3, 1))), (36, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (2, 2))), (41, .packing (some (2, 2))), (42, .packing (some (5, 1))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_224_ok : coreOK (setting 89 250 47) start finish core2_224 = true := by
  apply direct_ok <;> decide +kernel

def core2_225 : CoreCert :=
  ⟨16, [0, 1, 2, 3, 4, 5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (3, 2))), (3, .packing (some (2, 2))), (4, .symmetric 4 (some (3, 1))), (5, .packing (some (3, 1))), (37, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (5, 1))), (43, .packing (some (3, 2))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_225_ok : coreOK (setting 89 250 47) start finish core2_225 = true := by
  apply direct_ok <;> decide +kernel

def core2_226 : CoreCert :=
  ⟨19, [0, 1, 2, 3, 4, 5, 6, 38, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (38, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .symmetric 4 (some (3, 1))), (41, .packing (some (2, 2))), (42, .packing (some (2, 2))), (43, .symmetric 7 (some (5, 1))), (44, .packing (some (1, 3))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_226_ok : coreOK (setting 89 250 47) start finish core2_226 = true := by
  apply direct_ok <;> decide +kernel

def core2_227 : CoreCert :=
  ⟨22, [0, 1, 2, 3, 4, 5, 6, 7, 39, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (5, 1))), (4, .packing (some (2, 2))), (5, .packing (some (3, 1))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (39, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (2, 2))), (43, .packing (some (5, 1))), (44, .packing (some (3, 2))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_227_ok : coreOK (setting 89 250 47) start finish core2_227 = true := by
  apply direct_ok <;> decide +kernel

def core2_228 : CoreCert :=
  ⟨25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 40, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (3, 2))), (4, .packing (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (3, 1))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (40, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (5, 1))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_228_ok : coreOK (setting 89 250 47) start finish core2_228 = true := by
  apply direct_ok <;> decide +kernel

def core2_229 : CoreCert :=
  ⟨28, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 41, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .symmetric 7 (some (5, 1))), (5, .packing (some (2, 2))), (6, .packing (some (2, 2))), (7, .symmetric 4 (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (41, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .packing (some (2, 2))), (44, .packing (some (5, 1))), (45, .packing (some (1, 3))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_229_ok : coreOK (setting 89 250 47) start finish core2_229 = true := by
  apply direct_ok <;> decide +kernel

def core2_230 : CoreCert :=
  ⟨31, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 42, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (3, 1))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (42, .packing (some (3, 1))), (43, .symmetric 4 (some (3, 1))), (44, .packing (some (2, 2))), (45, .packing (some (3, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_230_ok : coreOK (setting 89 250 47) start finish core2_230 = true := by
  apply direct_ok <;> decide +kernel

def core2_231 : CoreCert :=
  ⟨34, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 43, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (3, 2))), (5, .packing (some (5, 1))), (6, .packing (some (2, 2))), (7, .packing (some (2, 2))), (8, .packing (some (3, 1))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (43, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (5, 1))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_231_ok : coreOK (setting 89 250 47) start finish core2_231 = true := by
  apply direct_ok <;> decide +kernel

def core2_232 : CoreCert :=
  ⟨37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (5, 1))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (44, .packing (some (3, 1))), (45, .packing (some (2, 2))), (46, .packing (some (1, 3)))], none, 1, false⟩]]⟩

private theorem core2_232_ok : coreOK (setting 89 250 47) start finish core2_232 = true := by
  apply direct_ok <;> decide +kernel

def core2_233 : CoreCert :=
  ⟨40, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (2, 2))), (8, .packing (some (2, 2))), (9, .packing (some (3, 1))), (10, .symmetric 4 (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (45, .packing (some (3, 1))), (46, .symmetric 7 (some (5, 1)))], none, 1, false⟩]]⟩

private theorem core2_233_ok : coreOK (setting 89 250 47) start finish core2_233 = true := by
  apply direct_ok <;> decide +kernel

def core2_234 : CoreCert :=
  ⟨43, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 46], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (3, 2))), (6, .packing (some (5, 1))), (7, .packing (some (5, 1))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (3, 1))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (46, .symmetric 4 (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_234_ok : coreOK (setting 89 250 47) start finish core2_234 = true := by
  apply direct_ok <;> decide +kernel

def core2_235 : CoreCert :=
  ⟨46, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [
   [⟨(NQ.ofFrac 133 440), (NQ.ofFrac 11 36), [(1, .packing (some (1, 3))), (2, .packing (some (1, 3))), (3, .packing (some (1, 3))), (4, .packing (some (1, 3))), (5, .packing (some (1, 3))), (6, .packing (some (3, 2))), (7, .packing (some (5, 1))), (8, .packing (some (2, 2))), (9, .packing (some (2, 2))), (10, .packing (some (2, 2))), (11, .packing (some (3, 1))), (12, .packing (some (3, 1))), (13, .packing (some (3, 1))), (14, .packing (some (3, 1))), (15, .packing (some (3, 1)))], none, 1, false⟩]]⟩

private theorem core2_235_ok : coreOK (setting 89 250 47) start finish core2_235 = true := by
  apply direct_ok <;> decide +kernel

def certs2 : List (ℕ × CoreCert) :=
  [(13, core2_0), (13, core2_1), (13, core2_2), (13, core2_3), (13, core2_4), (13, core2_5), (13, core2_6),
   (13, core2_7), (13, core2_8), (13, core2_9), (13, core2_10), (13, core2_11), (13, core2_12), (13, core2_13),
   (13, core2_14), (16, core2_15), (16, core2_16), (16, core2_17), (16, core2_18), (16, core2_19), (16, core2_20),
   (16, core2_21), (16, core2_22), (16, core2_23), (16, core2_24), (16, core2_25), (16, core2_26), (16, core2_27),
   (16, core2_28), (16, core2_29), (16, core2_30), (16, core2_31), (16, core2_32), (16, core2_33), (16, core2_34),
   (16, core2_35), (16, core2_36), (16, core2_37), (16, core2_38), (16, core2_39), (16, core2_40), (16, core2_41),
   (16, core2_42), (16, core2_43), (16, core2_44), (16, core2_45), (16, core2_46), (16, core2_47), (16, core2_48),
   (16, core2_49), (16, core2_50), (16, core2_51), (16, core2_52), (16, core2_53), (16, core2_54), (16, core2_55),
   (16, core2_56), (16, core2_57), (16, core2_58), (16, core2_59), (16, core2_60), (16, core2_61), (16, core2_62),
   (16, core2_63), (16, core2_64), (16, core2_65), (16, core2_66), (16, core2_67), (16, core2_68), (16, core2_69),
   (16, core2_70), (16, core2_71), (16, core2_72), (16, core2_73), (16, core2_74), (16, core2_75), (16, core2_76),
   (16, core2_77), (16, core2_78), (16, core2_79), (16, core2_80), (16, core2_81), (16, core2_82), (16, core2_83),
   (16, core2_84), (17, core2_85), (17, core2_86), (17, core2_87), (17, core2_88), (17, core2_89), (17, core2_90),
   (18, core2_91), (18, core2_92), (18, core2_93), (19, core2_94), (19, core2_95), (19, core2_96), (19, core2_97),
   (19, core2_98), (19, core2_99), (19, core2_100), (19, core2_101), (19, core2_102), (19, core2_103), (19, core2_104),
   (19, core2_105), (19, core2_106), (19, core2_107), (19, core2_108), (19, core2_109), (19, core2_110), (19, core2_111),
   (19, core2_112), (19, core2_113), (19, core2_114), (19, core2_115), (19, core2_116), (19, core2_117), (23, core2_118),
   (23, core2_119), (23, core2_120), (23, core2_121), (23, core2_122), (23, core2_123), (23, core2_124), (23, core2_125),
   (24, core2_126), (24, core2_127), (24, core2_128), (24, core2_129), (26, core2_130), (26, core2_131), (26, core2_132),
   (26, core2_133), (26, core2_134), (26, core2_135), (26, core2_136), (26, core2_137), (26, core2_138), (26, core2_139),
   (26, core2_140), (26, core2_141), (29, core2_142), (29, core2_143), (29, core2_144), (29, core2_145), (29, core2_146),
   (29, core2_147), (29, core2_148), (29, core2_149), (29, core2_150), (29, core2_151), (32, core2_152), (32, core2_153),
   (32, core2_154), (32, core2_155), (32, core2_156), (32, core2_157), (32, core2_158), (32, core2_159), (32, core2_160),
   (32, core2_161), (32, core2_162), (32, core2_163), (32, core2_164), (32, core2_165), (32, core2_166), (32, core2_167),
   (32, core2_168), (32, core2_169), (32, core2_170), (32, core2_171), (32, core2_172), (32, core2_173), (32, core2_174),
   (32, core2_175), (32, core2_176), (32, core2_177), (32, core2_178), (32, core2_179), (32, core2_180), (32, core2_181),
   (32, core2_182), (32, core2_183), (32, core2_184), (32, core2_185), (32, core2_186), (32, core2_187), (38, core2_188),
   (38, core2_189), (38, core2_190), (38, core2_191), (38, core2_192), (38, core2_193), (38, core2_194), (38, core2_195),
   (38, core2_196), (38, core2_197), (38, core2_198), (38, core2_199), (38, core2_200), (38, core2_201), (38, core2_202),
   (38, core2_203), (38, core2_204), (38, core2_205), (41, core2_206), (41, core2_207), (41, core2_208), (41, core2_209),
   (41, core2_210), (41, core2_211), (41, core2_212), (41, core2_213), (41, core2_214), (41, core2_215), (41, core2_216),
   (41, core2_217), (41, core2_218), (41, core2_219), (47, core2_220), (47, core2_221), (47, core2_222), (47, core2_223),
   (47, core2_224), (47, core2_225), (47, core2_226), (47, core2_227), (47, core2_228), (47, core2_229), (47, core2_230),
   (47, core2_231), (47, core2_232), (47, core2_233), (47, core2_234), (47, core2_235)]

theorem certs2_ok : certs2.all (fun r => coreOK (setting 89 250 r.1) start finish r.2) = true := by
  unfold certs2
  refine all_cons_ok core2_0_ok ?_
  refine all_cons_ok core2_1_ok ?_
  refine all_cons_ok core2_2_ok ?_
  refine all_cons_ok core2_3_ok ?_
  refine all_cons_ok core2_4_ok ?_
  refine all_cons_ok core2_5_ok ?_
  refine all_cons_ok core2_6_ok ?_
  refine all_cons_ok core2_7_ok ?_
  refine all_cons_ok core2_8_ok ?_
  refine all_cons_ok core2_9_ok ?_
  refine all_cons_ok core2_10_ok ?_
  refine all_cons_ok core2_11_ok ?_
  refine all_cons_ok core2_12_ok ?_
  refine all_cons_ok core2_13_ok ?_
  refine all_cons_ok core2_14_ok ?_
  refine all_cons_ok core2_15_ok ?_
  refine all_cons_ok core2_16_ok ?_
  refine all_cons_ok core2_17_ok ?_
  refine all_cons_ok core2_18_ok ?_
  refine all_cons_ok core2_19_ok ?_
  refine all_cons_ok core2_20_ok ?_
  refine all_cons_ok core2_21_ok ?_
  refine all_cons_ok core2_22_ok ?_
  refine all_cons_ok core2_23_ok ?_
  refine all_cons_ok core2_24_ok ?_
  refine all_cons_ok core2_25_ok ?_
  refine all_cons_ok core2_26_ok ?_
  refine all_cons_ok core2_27_ok ?_
  refine all_cons_ok core2_28_ok ?_
  refine all_cons_ok core2_29_ok ?_
  refine all_cons_ok core2_30_ok ?_
  refine all_cons_ok core2_31_ok ?_
  refine all_cons_ok core2_32_ok ?_
  refine all_cons_ok core2_33_ok ?_
  refine all_cons_ok core2_34_ok ?_
  refine all_cons_ok core2_35_ok ?_
  refine all_cons_ok core2_36_ok ?_
  refine all_cons_ok core2_37_ok ?_
  refine all_cons_ok core2_38_ok ?_
  refine all_cons_ok core2_39_ok ?_
  refine all_cons_ok core2_40_ok ?_
  refine all_cons_ok core2_41_ok ?_
  refine all_cons_ok core2_42_ok ?_
  refine all_cons_ok core2_43_ok ?_
  refine all_cons_ok core2_44_ok ?_
  refine all_cons_ok core2_45_ok ?_
  refine all_cons_ok core2_46_ok ?_
  refine all_cons_ok core2_47_ok ?_
  refine all_cons_ok core2_48_ok ?_
  refine all_cons_ok core2_49_ok ?_
  refine all_cons_ok core2_50_ok ?_
  refine all_cons_ok core2_51_ok ?_
  refine all_cons_ok core2_52_ok ?_
  refine all_cons_ok core2_53_ok ?_
  refine all_cons_ok core2_54_ok ?_
  refine all_cons_ok core2_55_ok ?_
  refine all_cons_ok core2_56_ok ?_
  refine all_cons_ok core2_57_ok ?_
  refine all_cons_ok core2_58_ok ?_
  refine all_cons_ok core2_59_ok ?_
  refine all_cons_ok core2_60_ok ?_
  refine all_cons_ok core2_61_ok ?_
  refine all_cons_ok core2_62_ok ?_
  refine all_cons_ok core2_63_ok ?_
  refine all_cons_ok core2_64_ok ?_
  refine all_cons_ok core2_65_ok ?_
  refine all_cons_ok core2_66_ok ?_
  refine all_cons_ok core2_67_ok ?_
  refine all_cons_ok core2_68_ok ?_
  refine all_cons_ok core2_69_ok ?_
  refine all_cons_ok core2_70_ok ?_
  refine all_cons_ok core2_71_ok ?_
  refine all_cons_ok core2_72_ok ?_
  refine all_cons_ok core2_73_ok ?_
  refine all_cons_ok core2_74_ok ?_
  refine all_cons_ok core2_75_ok ?_
  refine all_cons_ok core2_76_ok ?_
  refine all_cons_ok core2_77_ok ?_
  refine all_cons_ok core2_78_ok ?_
  refine all_cons_ok core2_79_ok ?_
  refine all_cons_ok core2_80_ok ?_
  refine all_cons_ok core2_81_ok ?_
  refine all_cons_ok core2_82_ok ?_
  refine all_cons_ok core2_83_ok ?_
  refine all_cons_ok core2_84_ok ?_
  refine all_cons_ok core2_85_ok ?_
  refine all_cons_ok core2_86_ok ?_
  refine all_cons_ok core2_87_ok ?_
  refine all_cons_ok core2_88_ok ?_
  refine all_cons_ok core2_89_ok ?_
  refine all_cons_ok core2_90_ok ?_
  refine all_cons_ok core2_91_ok ?_
  refine all_cons_ok core2_92_ok ?_
  refine all_cons_ok core2_93_ok ?_
  refine all_cons_ok core2_94_ok ?_
  refine all_cons_ok core2_95_ok ?_
  refine all_cons_ok core2_96_ok ?_
  refine all_cons_ok core2_97_ok ?_
  refine all_cons_ok core2_98_ok ?_
  refine all_cons_ok core2_99_ok ?_
  refine all_cons_ok core2_100_ok ?_
  refine all_cons_ok core2_101_ok ?_
  refine all_cons_ok core2_102_ok ?_
  refine all_cons_ok core2_103_ok ?_
  refine all_cons_ok core2_104_ok ?_
  refine all_cons_ok core2_105_ok ?_
  refine all_cons_ok core2_106_ok ?_
  refine all_cons_ok core2_107_ok ?_
  refine all_cons_ok core2_108_ok ?_
  refine all_cons_ok core2_109_ok ?_
  refine all_cons_ok core2_110_ok ?_
  refine all_cons_ok core2_111_ok ?_
  refine all_cons_ok core2_112_ok ?_
  refine all_cons_ok core2_113_ok ?_
  refine all_cons_ok core2_114_ok ?_
  refine all_cons_ok core2_115_ok ?_
  refine all_cons_ok core2_116_ok ?_
  refine all_cons_ok core2_117_ok ?_
  refine all_cons_ok core2_118_ok ?_
  refine all_cons_ok core2_119_ok ?_
  refine all_cons_ok core2_120_ok ?_
  refine all_cons_ok core2_121_ok ?_
  refine all_cons_ok core2_122_ok ?_
  refine all_cons_ok core2_123_ok ?_
  refine all_cons_ok core2_124_ok ?_
  refine all_cons_ok core2_125_ok ?_
  refine all_cons_ok core2_126_ok ?_
  refine all_cons_ok core2_127_ok ?_
  refine all_cons_ok core2_128_ok ?_
  refine all_cons_ok core2_129_ok ?_
  refine all_cons_ok core2_130_ok ?_
  refine all_cons_ok core2_131_ok ?_
  refine all_cons_ok core2_132_ok ?_
  refine all_cons_ok core2_133_ok ?_
  refine all_cons_ok core2_134_ok ?_
  refine all_cons_ok core2_135_ok ?_
  refine all_cons_ok core2_136_ok ?_
  refine all_cons_ok core2_137_ok ?_
  refine all_cons_ok core2_138_ok ?_
  refine all_cons_ok core2_139_ok ?_
  refine all_cons_ok core2_140_ok ?_
  refine all_cons_ok core2_141_ok ?_
  refine all_cons_ok core2_142_ok ?_
  refine all_cons_ok core2_143_ok ?_
  refine all_cons_ok core2_144_ok ?_
  refine all_cons_ok core2_145_ok ?_
  refine all_cons_ok core2_146_ok ?_
  refine all_cons_ok core2_147_ok ?_
  refine all_cons_ok core2_148_ok ?_
  refine all_cons_ok core2_149_ok ?_
  refine all_cons_ok core2_150_ok ?_
  refine all_cons_ok core2_151_ok ?_
  refine all_cons_ok core2_152_ok ?_
  refine all_cons_ok core2_153_ok ?_
  refine all_cons_ok core2_154_ok ?_
  refine all_cons_ok core2_155_ok ?_
  refine all_cons_ok core2_156_ok ?_
  refine all_cons_ok core2_157_ok ?_
  refine all_cons_ok core2_158_ok ?_
  refine all_cons_ok core2_159_ok ?_
  refine all_cons_ok core2_160_ok ?_
  refine all_cons_ok core2_161_ok ?_
  refine all_cons_ok core2_162_ok ?_
  refine all_cons_ok core2_163_ok ?_
  refine all_cons_ok core2_164_ok ?_
  refine all_cons_ok core2_165_ok ?_
  refine all_cons_ok core2_166_ok ?_
  refine all_cons_ok core2_167_ok ?_
  refine all_cons_ok core2_168_ok ?_
  refine all_cons_ok core2_169_ok ?_
  refine all_cons_ok core2_170_ok ?_
  refine all_cons_ok core2_171_ok ?_
  refine all_cons_ok core2_172_ok ?_
  refine all_cons_ok core2_173_ok ?_
  refine all_cons_ok core2_174_ok ?_
  refine all_cons_ok core2_175_ok ?_
  refine all_cons_ok core2_176_ok ?_
  refine all_cons_ok core2_177_ok ?_
  refine all_cons_ok core2_178_ok ?_
  refine all_cons_ok core2_179_ok ?_
  refine all_cons_ok core2_180_ok ?_
  refine all_cons_ok core2_181_ok ?_
  refine all_cons_ok core2_182_ok ?_
  refine all_cons_ok core2_183_ok ?_
  refine all_cons_ok core2_184_ok ?_
  refine all_cons_ok core2_185_ok ?_
  refine all_cons_ok core2_186_ok ?_
  refine all_cons_ok core2_187_ok ?_
  refine all_cons_ok core2_188_ok ?_
  refine all_cons_ok core2_189_ok ?_
  refine all_cons_ok core2_190_ok ?_
  refine all_cons_ok core2_191_ok ?_
  refine all_cons_ok core2_192_ok ?_
  refine all_cons_ok core2_193_ok ?_
  refine all_cons_ok core2_194_ok ?_
  refine all_cons_ok core2_195_ok ?_
  refine all_cons_ok core2_196_ok ?_
  refine all_cons_ok core2_197_ok ?_
  refine all_cons_ok core2_198_ok ?_
  refine all_cons_ok core2_199_ok ?_
  refine all_cons_ok core2_200_ok ?_
  refine all_cons_ok core2_201_ok ?_
  refine all_cons_ok core2_202_ok ?_
  refine all_cons_ok core2_203_ok ?_
  refine all_cons_ok core2_204_ok ?_
  refine all_cons_ok core2_205_ok ?_
  refine all_cons_ok core2_206_ok ?_
  refine all_cons_ok core2_207_ok ?_
  refine all_cons_ok core2_208_ok ?_
  refine all_cons_ok core2_209_ok ?_
  refine all_cons_ok core2_210_ok ?_
  refine all_cons_ok core2_211_ok ?_
  refine all_cons_ok core2_212_ok ?_
  refine all_cons_ok core2_213_ok ?_
  refine all_cons_ok core2_214_ok ?_
  refine all_cons_ok core2_215_ok ?_
  refine all_cons_ok core2_216_ok ?_
  refine all_cons_ok core2_217_ok ?_
  refine all_cons_ok core2_218_ok ?_
  refine all_cons_ok core2_219_ok ?_
  refine all_cons_ok core2_220_ok ?_
  refine all_cons_ok core2_221_ok ?_
  refine all_cons_ok core2_222_ok ?_
  refine all_cons_ok core2_223_ok ?_
  refine all_cons_ok core2_224_ok ?_
  refine all_cons_ok core2_225_ok ?_
  refine all_cons_ok core2_226_ok ?_
  refine all_cons_ok core2_227_ok ?_
  refine all_cons_ok core2_228_ok ?_
  refine all_cons_ok core2_229_ok ?_
  refine all_cons_ok core2_230_ok ?_
  refine all_cons_ok core2_231_ok ?_
  refine all_cons_ok core2_232_ok ?_
  refine all_cons_ok core2_233_ok ?_
  refine all_cons_ok core2_234_ok ?_
  refine all_cons_ok core2_235_ok ?_
  rfl

end Erdos361.Certificates.Row26Left.RatedWidths
