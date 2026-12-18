module

public import Erdos361.Certificates.Row26Left.RectangleUpper

/-! # The upper left Apéry rectangle witnesses (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.RectangleUpper

def cell0 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell0_ok : cell0.ok = true := by decide +kernel

def cell1 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 17 600), (NQ.ofFrac 43 1500), 0⟩, .shifted⟩

private theorem cell1_ok : cell1.ok = true := by decide +kernel

def cell2 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell2_ok : cell2.ok = true := by decide +kernel

def cell3 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell3_ok : cell3.ok = true := by decide +kernel

def cell4 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell4_ok : cell4.ok = true := by decide +kernel

def cell5 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell5_ok : cell5.ok = true := by decide +kernel

def cell6 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell6_ok : cell6.ok = true := by decide +kernel

def cell7 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩)])⟩

private theorem cell7_ok : cell7.ok = true := by decide +kernel

def cell8 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell8_ok : cell8.ok = true := by decide +kernel

def cell9 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000)), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell9_ok : cell9.ok = true := by decide +kernel

def cell10 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩)])⟩

private theorem cell10_ok : cell10.ok = true := by decide +kernel

def cell11 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.donor 6 (NQ.ofFrac 116471 11334400) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 116471 11334400)), (.ofNQ (NQ.ofFrac 116471 11334400)), (.ofNQ (NQ.ofFrac 116471 11334400)), (.ofNQ (NQ.ofFrac 116471 11334400))⟩)])⟩

private theorem cell11_ok : cell11.ok = true := by decide +kernel

def cell12 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 0⟩, .shifted⟩

private theorem cell12_ok : cell12.ok = true := by decide +kernel

def cell13 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell13_ok : cell13.ok = true := by decide +kernel

def cell14 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell14_ok : cell14.ok = true := by decide +kernel

def cell15 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell15_ok : cell15.ok = true := by decide +kernel

def cell16 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell16_ok : cell16.ok = true := by decide +kernel

def cell17 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩)])⟩

private theorem cell17_ok : cell17.ok = true := by decide +kernel

def cell18 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3043 250000)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 3043 250000)), (.ofNQ (NQ.ofFrac 18437 1500000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell18_ok : cell18.ok = true := by decide +kernel

def cell19 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 103 3000), (NQ.ofFrac 69 2000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 69 4000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 12351 1000000)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 12351 1000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000))⟩)])⟩

private theorem cell19_ok : cell19.ok = true := by decide +kernel

def cell20 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 9793 32384), (NQ.ofFrac 69 2000), (NQ.ofFrac 83 2400), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 83 4800)), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 83 4800))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6141 500000)), (.ofNQ (NQ.ofFrac 7387 600000)), (.ofNQ (NQ.ofFrac 6141 500000)), (.ofNQ (NQ.ofFrac 7387 600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 29797 2400000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 29797 2400000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 29797 2400000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 29797 2400000))⟩)])⟩

private theorem cell20_ok : cell20.ok = true := by decide +kernel

def cell21 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 9793 32384), (NQ.ofFrac 83 2400), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83 4800)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 83 4800)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5893 480000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 5893 480000)), (.ofNQ (NQ.ofFrac 923 75000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29797 2400000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 29797 2400000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29797 2400000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 29797 2400000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell21_ok : cell21.ok = true := by decide +kernel

def cell22 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 9793 32384), (NQ.ofFrac 24493 80960), (NQ.ofFrac 69 2000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6141 500000)), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 6141 500000)), (.ofNQ (NQ.ofFrac 1157 93750))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell22_ok : cell22.ok = true := by decide +kernel

def cell23 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 13 375), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 2625)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 13 2625)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell23_ok : cell23.ok = true := by decide +kernel

def cell24 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell24_ok : cell24.ok = true := by decide +kernel

def cell25 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.donor 6 (NQ.ofFrac 335167 48576000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 335167 48576000)), (.ofNQ (NQ.ofFrac 335167 48576000)), (.ofNQ (NQ.ofFrac 335167 48576000)), (.ofNQ (NQ.ofFrac 335167 48576000))⟩)])⟩

private theorem cell25_ok : cell25.ok = true := by decide +kernel

def cell26 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 320999 48576000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 320999 48576000)), (.ofNQ (NQ.ofFrac 320999 48576000)), (.ofNQ (NQ.ofFrac 320999 48576000)), (.ofNQ (NQ.ofFrac 320999 48576000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩)])⟩

private theorem cell26_ok : cell26.ok = true := by decide +kernel

def cell27 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell27_ok : cell27.ok = true := by decide +kernel

def cell28 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 17 600), (NQ.ofFrac 57 2000), 10⟩, (.dual [
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 4047 400000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 4047 400000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 57 4000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 57 4000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 57 12500)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 57 12500))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩)])⟩

private theorem cell28_ok : cell28.ok = true := by decide +kernel

def cell29 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 57 2000), (NQ.ofFrac 43 1500), 0⟩, .shifted⟩

private theorem cell29_ok : cell29.ok = true := by decide +kernel

def cell30 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell30_ok : cell30.ok = true := by decide +kernel

def cell31 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell31_ok : cell31.ok = true := by decide +kernel

def cell32 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell32_ok : cell32.ok = true := by decide +kernel

def cell33 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell33_ok : cell33.ok = true := by decide +kernel

def cell34 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell34_ok : cell34.ok = true := by decide +kernel

def cell35 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩)])⟩

private theorem cell35_ok : cell35.ok = true := by decide +kernel

def cell36 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell36_ok : cell36.ok = true := by decide +kernel

def cell37 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000)), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell37_ok : cell37.ok = true := by decide +kernel

def cell38 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell38_ok : cell38.ok = true := by decide +kernel

def cell39 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.donor 6 (NQ.ofFrac 58603 5667200) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 58603 5667200)), (.ofNQ (NQ.ofFrac 58603 5667200)), (.ofNQ (NQ.ofFrac 58603 5667200)), (.ofNQ (NQ.ofFrac 58603 5667200))⟩)])⟩

private theorem cell39_ok : cell39.ok = true := by decide +kernel

def cell40 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 0⟩, .shifted⟩

private theorem cell40_ok : cell40.ok = true := by decide +kernel

def cell41 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell41_ok : cell41.ok = true := by decide +kernel

def cell42 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell42_ok : cell42.ok = true := by decide +kernel

def cell43 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell43_ok : cell43.ok = true := by decide +kernel

def cell44 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell44_ok : cell44.ok = true := by decide +kernel

def cell45 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩)])⟩

private theorem cell45_ok : cell45.ok = true := by decide +kernel

def cell46 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell46_ok : cell46.ok = true := by decide +kernel

def cell47 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 103 3000), (NQ.ofFrac 69 2000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 69 4000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 12351 1000000)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 12351 1000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 24771 2000000))⟩)])⟩

private theorem cell47_ok : cell47.ok = true := by decide +kernel

def cell48 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 69 2000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 69 4000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6141 500000)), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 6141 500000)), (.ofNQ (NQ.ofFrac 1157 93750))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 24771 2000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell48_ok : cell48.ok = true := by decide +kernel

def cell49 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 49007 161920), (NQ.ofFrac 13 375), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 2625)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 13 2625)), (.ofNQ (NQ.ofFrac 209 42000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell49_ok : cell49.ok = true := by decide +kernel

def cell50 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49007 161920), (NQ.ofFrac 12257 40480), (NQ.ofFrac 13 375), (NQ.ofFrac 139 4000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩)])⟩

private theorem cell50_ok : cell50.ok = true := by decide +kernel

def cell51 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49007 161920), (NQ.ofFrac 12257 40480), (NQ.ofFrac 139 4000), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 28000)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 139 28000)), (.ofNQ (NQ.ofFrac 209 42000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell51_ok : cell51.ok = true := by decide +kernel

def cell52 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 209 6000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell52_ok : cell52.ok = true := by decide +kernel

def cell53 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell53_ok : cell53.ok = true := by decide +kernel

def cell54 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.donor 6 (NQ.ofFrac 168371 24288000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 168371 24288000)), (.ofNQ (NQ.ofFrac 168371 24288000)), (.ofNQ (NQ.ofFrac 168371 24288000)), (.ofNQ (NQ.ofFrac 168371 24288000))⟩)])⟩

private theorem cell54_ok : cell54.ok = true := by decide +kernel

def cell55 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 161287 24288000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 161287 24288000)), (.ofNQ (NQ.ofFrac 161287 24288000)), (.ofNQ (NQ.ofFrac 161287 24288000)), (.ofNQ (NQ.ofFrac 161287 24288000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩)])⟩

private theorem cell55_ok : cell55.ok = true := by decide +kernel

def cell56 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell56_ok : cell56.ok = true := by decide +kernel

def cell57 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 17 600), (NQ.ofFrac 57 2000), 10⟩, (.dual [
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 4047 400000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 4047 400000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 57 4000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 57 4000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 57 12500)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 57 12500))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩)])⟩

private theorem cell57_ok : cell57.ok = true := by decide +kernel

def cell58 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 57 2000), (NQ.ofFrac 43 1500), 0⟩, .shifted⟩

private theorem cell58_ok : cell58.ok = true := by decide +kernel

def cell59 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell59_ok : cell59.ok = true := by decide +kernel

def cell60 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell60_ok : cell60.ok = true := by decide +kernel

def cell61 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell61_ok : cell61.ok = true := by decide +kernel

def cell62 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell62_ok : cell62.ok = true := by decide +kernel

def cell63 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell63_ok : cell63.ok = true := by decide +kernel

def cell64 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩)])⟩

private theorem cell64_ok : cell64.ok = true := by decide +kernel

def cell65 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell65_ok : cell65.ok = true := by decide +kernel

def cell66 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000)), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell66_ok : cell66.ok = true := by decide +kernel

def cell67 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell67_ok : cell67.ok = true := by decide +kernel

def cell68 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.donor 6 (NQ.ofFrac 117941 11334400) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 117941 11334400)), (.ofNQ (NQ.ofFrac 117941 11334400)), (.ofNQ (NQ.ofFrac 117941 11334400)), (.ofNQ (NQ.ofFrac 117941 11334400))⟩)])⟩

private theorem cell68_ok : cell68.ok = true := by decide +kernel

def cell69 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 0⟩, .shifted⟩

private theorem cell69_ok : cell69.ok = true := by decide +kernel

def cell70 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell70_ok : cell70.ok = true := by decide +kernel

def cell71 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell71_ok : cell71.ok = true := by decide +kernel

def cell72 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell72_ok : cell72.ok = true := by decide +kernel

def cell73 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell73_ok : cell73.ok = true := by decide +kernel

def cell74 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 103 2024000)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell74_ok : cell74.ok = true := by decide +kernel

def cell75 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell75_ok : cell75.ok = true := by decide +kernel

def cell76 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 103 3000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell76_ok : cell76.ok = true := by decide +kernel

def cell77 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4459 14720), (NQ.ofFrac 13 375), (NQ.ofFrac 139 4000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩)])⟩

private theorem cell77_ok : cell77.ok = true := by decide +kernel

def cell78 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4459 14720), (NQ.ofFrac 139 4000), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 28000)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 139 28000)), (.ofNQ (NQ.ofFrac 209 42000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell78_ok : cell78.ok = true := by decide +kernel

def cell79 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4459 14720), (NQ.ofFrac 4907 16192), (NQ.ofFrac 13 375), (NQ.ofFrac 139 4000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩)])⟩

private theorem cell79_ok : cell79.ok = true := by decide +kernel

def cell80 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4459 14720), (NQ.ofFrac 4907 16192), (NQ.ofFrac 139 4000), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 28000)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 139 28000)), (.ofNQ (NQ.ofFrac 209 42000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell80_ok : cell80.ok = true := by decide +kernel

def cell81 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 209 6000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell81_ok : cell81.ok = true := by decide +kernel

def cell82 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell82_ok : cell82.ok = true := by decide +kernel

def cell83 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.donor 6 (NQ.ofFrac 338317 48576000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 338317 48576000)), (.ofNQ (NQ.ofFrac 338317 48576000)), (.ofNQ (NQ.ofFrac 338317 48576000)), (.ofNQ (NQ.ofFrac 338317 48576000))⟩)])⟩

private theorem cell83_ok : cell83.ok = true := by decide +kernel

def cell84 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 324149 48576000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 324149 48576000)), (.ofNQ (NQ.ofFrac 324149 48576000)), (.ofNQ (NQ.ofFrac 324149 48576000)), (.ofNQ (NQ.ofFrac 324149 48576000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩)])⟩

private theorem cell84_ok : cell84.ok = true := by decide +kernel

def cell85 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell85_ok : cell85.ok = true := by decide +kernel

def cell86 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 17 600), (NQ.ofFrac 57 2000), 10⟩, (.dual [
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 4047 400000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 4047 400000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 57 4000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 57 4000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 57 12500)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 57 12500))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 20463 2000000))⟩)])⟩

private theorem cell86_ok : cell86.ok = true := by decide +kernel

def cell87 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 57 2000), (NQ.ofFrac 43 1500), 0⟩, .shifted⟩

private theorem cell87_ok : cell87.ok = true := by decide +kernel

def cell88 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell88_ok : cell88.ok = true := by decide +kernel

def cell89 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell89_ok : cell89.ok = true := by decide +kernel

def cell90 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell90_ok : cell90.ok = true := by decide +kernel

def cell91 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell91_ok : cell91.ok = true := by decide +kernel

def cell92 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell92_ok : cell92.ok = true := by decide +kernel

def cell93 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 91 6000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 9347 607200)), (.ofNQ (NQ.ofFrac 23 1500))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩)])⟩

private theorem cell93_ok : cell93.ok = true := by decide +kernel

def cell94 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell94_ok : cell94.ok = true := by decide +kernel

def cell95 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000)), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell95_ok : cell95.ok = true := by decide +kernel

def cell96 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell96_ok : cell96.ok = true := by decide +kernel

def cell97 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.donor 6 (NQ.ofFrac 29669 2833600) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29669 2833600)), (.ofNQ (NQ.ofFrac 29669 2833600)), (.ofNQ (NQ.ofFrac 29669 2833600)), (.ofNQ (NQ.ofFrac 29669 2833600))⟩)])⟩

private theorem cell97_ok : cell97.ok = true := by decide +kernel

def cell98 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000))⟩),
    (.donor 6 (NQ.ofFrac 141261 14168000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 141261 14168000)), (.ofNQ (NQ.ofFrac 141261 14168000)), (.ofNQ (NQ.ofFrac 141261 14168000)), (.ofNQ (NQ.ofFrac 141261 14168000))⟩)])⟩

private theorem cell98_ok : cell98.ok = true := by decide +kernel

def cell99 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell99_ok : cell99.ok = true := by decide +kernel

def cell100 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell100_ok : cell100.ok = true := by decide +kernel

def cell101 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell101_ok : cell101.ok = true := by decide +kernel

def cell102 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell102_ok : cell102.ok = true := by decide +kernel

def cell103 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 2024000)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 157 506000)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell103_ok : cell103.ok = true := by decide +kernel

def cell104 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell104_ok : cell104.ok = true := by decide +kernel

def cell105 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 103 3000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell105_ok : cell105.ok = true := by decide +kernel

def cell106 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 49091 161920), (NQ.ofFrac 13 375), (NQ.ofFrac 139 4000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 139 8000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 9869 800000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 49901 4000000))⟩)])⟩

private theorem cell106_ok : cell106.ok = true := by decide +kernel

def cell107 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 98161 323840), (NQ.ofFrac 139 4000), (NQ.ofFrac 167 4800), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 167 9600)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 167 9600))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 11857 960000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 11857 960000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 59953 4800000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 59953 4800000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 59953 4800000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 59953 4800000))⟩)])⟩

private theorem cell107_ok : cell107.ok = true := by decide +kernel

def cell108 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 98161 323840), (NQ.ofFrac 167 4800), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 167 9600)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 167 9600)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11857 960000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 11857 960000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 59953 4800000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 59953 4800000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 167 33600)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 167 33600)), (.ofNQ (NQ.ofFrac 209 42000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 4800000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 59953 4800000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell108_ok : cell108.ok = true := by decide +kernel

def cell109 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 98161 323840), (NQ.ofFrac 49091 161920), (NQ.ofFrac 139 4000), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 139 8000)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 9869 800000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 49901 4000000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell109_ok : cell109.ok = true := by decide +kernel

def cell110 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49091 161920), (NQ.ofFrac 6139 20240), (NQ.ofFrac 13 375), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 923 75000)), (.ofNQ (NQ.ofFrac 14839 1200000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell110_ok : cell110.ok = true := by decide +kernel

def cell111 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 209 6000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell111_ok : cell111.ok = true := by decide +kernel

def cell112 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell112_ok : cell112.ok = true := by decide +kernel

def cell113 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.donor 6 (NQ.ofFrac 84973 12144000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 84973 12144000)), (.ofNQ (NQ.ofFrac 84973 12144000)), (.ofNQ (NQ.ofFrac 84973 12144000)), (.ofNQ (NQ.ofFrac 84973 12144000))⟩)])⟩

private theorem cell113_ok : cell113.ok = true := by decide +kernel

def cell114 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 81431 12144000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 81431 12144000)), (.ofNQ (NQ.ofFrac 81431 12144000)), (.ofNQ (NQ.ofFrac 81431 12144000)), (.ofNQ (NQ.ofFrac 81431 12144000))⟩)])⟩

private theorem cell114_ok : cell114.ok = true := by decide +kernel

def cell115 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell115_ok : cell115.ok = true := by decide +kernel

def cell116 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 17 600), (NQ.ofFrac 43 1500), 10⟩, (.dual [
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩)])⟩

private theorem cell116_ok : cell116.ok = true := by decide +kernel

def cell117 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell117_ok : cell117.ok = true := by decide +kernel

def cell118 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell118_ok : cell118.ok = true := by decide +kernel

def cell119 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell119_ok : cell119.ok = true := by decide +kernel

def cell120 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell120_ok : cell120.ok = true := by decide +kernel

def cell121 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell121_ok : cell121.ok = true := by decide +kernel

def cell122 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 10⟩, (.dual [
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9347 607200)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 19009 1214400)), (.ofNQ (NQ.ofFrac 23 1500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.physical 9), ⟨[9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 287 1214400)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell122_ok : cell122.ok = true := by decide +kernel

def cell123 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 4117 375000)), (.ofNQ (NQ.ofFrac 5549 500000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell123_ok : cell123.ok = true := by decide +kernel

def cell124 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000)), (.ofNQ (NQ.ofFrac 2759 250000)), (.ofNQ (NQ.ofFrac 4183 375000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell124_ok : cell124.ok = true := by decide +kernel

def cell125 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell125_ok : cell125.ok = true := by decide +kernel

def cell126 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.donor 6 (NQ.ofFrac 119411 11334400) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119411 11334400)), (.ofNQ (NQ.ofFrac 119411 11334400)), (.ofNQ (NQ.ofFrac 119411 11334400)), (.ofNQ (NQ.ofFrac 119411 11334400))⟩)])⟩

private theorem cell126_ok : cell126.ok = true := by decide +kernel

def cell127 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000))⟩),
    (.donor 6 (NQ.ofFrac 568719 56672000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 568719 56672000)), (.ofNQ (NQ.ofFrac 568719 56672000)), (.ofNQ (NQ.ofFrac 568719 56672000)), (.ofNQ (NQ.ofFrac 568719 56672000))⟩)])⟩

private theorem cell127_ok : cell127.ok = true := by decide +kernel

def cell128 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell128_ok : cell128.ok = true := by decide +kernel

def cell129 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell129_ok : cell129.ok = true := by decide +kernel

def cell130 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell130_ok : cell130.ok = true := by decide +kernel

def cell131 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell131_ok : cell131.ok = true := by decide +kernel

def cell132 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 101 6000)), (.ofNQ (NQ.ofFrac 17 1000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36259 3000000)), (.ofNQ (NQ.ofFrac 6103 500000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 157 506000)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 1153 2024000)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell132_ok : cell132.ok = true := by decide +kernel

def cell133 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell133_ok : cell133.ok = true := by decide +kernel

def cell134 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 103 3000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell134_ok : cell134.ok = true := by decide +kernel

def cell135 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 13 375), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 18601 1500000)), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 18601 1500000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell135_ok : cell135.ok = true := by decide +kernel

def cell136 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 49133 161920), (NQ.ofFrac 209 6000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell136_ok : cell136.ok = true := by decide +kernel

def cell137 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49133 161920), (NQ.ofFrac 98287 323840), (NQ.ofFrac 209 6000), (NQ.ofFrac 419 12000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 209 42000)), (.ofNQ (NQ.ofFrac 419 84000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩)])⟩

private theorem cell137_ok : cell137.ok = true := by decide +kernel

def cell138 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 98287 323840), (NQ.ofFrac 24577 80960), (NQ.ofFrac 209 6000), (NQ.ofFrac 419 12000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩)])⟩

private theorem cell138_ok : cell138.ok = true := by decide +kernel

def cell139 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49133 161920), (NQ.ofFrac 24577 80960), (NQ.ofFrac 419 12000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell139_ok : cell139.ok = true := by decide +kernel

def cell140 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell140_ok : cell140.ok = true := by decide +kernel

def cell141 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩)])⟩

private theorem cell141_ok : cell141.ok = true := by decide +kernel

def cell142 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 327299 48576000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 327299 48576000)), (.ofNQ (NQ.ofFrac 327299 48576000)), (.ofNQ (NQ.ofFrac 327299 48576000)), (.ofNQ (NQ.ofFrac 327299 48576000))⟩)])⟩

private theorem cell142_ok : cell142.ok = true := by decide +kernel

def cell143 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell143_ok : cell143.ok = true := by decide +kernel

def cell144 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 17 600), (NQ.ofFrac 43 1500), 10⟩, (.dual [
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩)])⟩

private theorem cell144_ok : cell144.ok = true := by decide +kernel

def cell145 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell145_ok : cell145.ok = true := by decide +kernel

def cell146 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell146_ok : cell146.ok = true := by decide +kernel

def cell147 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell147_ok : cell147.ok = true := by decide +kernel

def cell148 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell148_ok : cell148.ok = true := by decide +kernel

def cell149 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell149_ok : cell149.ok = true := by decide +kernel

def cell150 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 10⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19009 1214400)), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 4831 303600)), (.ofNQ (NQ.ofFrac 9409 607200))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.physical 9), ⟨[9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 287 1214400)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 301 607200)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell150_ok : cell150.ok = true := by decide +kernel

def cell151 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1500)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 9409 607200)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell151_ok : cell151.ok = true := by decide +kernel

def cell152 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 8413 750000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 8413 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell152_ok : cell152.ok = true := by decide +kernel

def cell153 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell153_ok : cell153.ok = true := by decide +kernel

def cell154 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 4 875)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 4 875))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 71 6250)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 71 6250))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩)])⟩

private theorem cell154_ok : cell154.ok = true := by decide +kernel

def cell155 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000))⟩),
    (.donor 6 (NQ.ofFrac 286197 28336000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 286197 28336000)), (.ofNQ (NQ.ofFrac 286197 28336000)), (.ofNQ (NQ.ofFrac 286197 28336000)), (.ofNQ (NQ.ofFrac 286197 28336000))⟩)])⟩

private theorem cell155_ok : cell155.ok = true := by decide +kernel

def cell156 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell156_ok : cell156.ok = true := by decide +kernel

def cell157 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell157_ok : cell157.ok = true := by decide +kernel

def cell158 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell158_ok : cell158.ok = true := by decide +kernel

def cell159 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell159_ok : cell159.ok = true := by decide +kernel

def cell160 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 0⟩, .shifted⟩

private theorem cell160_ok : cell160.ok = true := by decide +kernel

def cell161 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell161_ok : cell161.ok = true := by decide +kernel

def cell162 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 103 3000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell162_ok : cell162.ok = true := by decide +kernel

def cell163 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 13 375), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 18601 1500000)), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 18601 1500000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell163_ok : cell163.ok = true := by decide +kernel

def cell164 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 9835 32384), (NQ.ofFrac 209 6000), (NQ.ofFrac 419 12000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩)])⟩

private theorem cell164_ok : cell164.ok = true := by decide +kernel

def cell165 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 9835 32384), (NQ.ofFrac 419 12000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell165_ok : cell165.ok = true := by decide +kernel

def cell166 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 9835 32384), (NQ.ofFrac 12299 40480), (NQ.ofFrac 209 6000), (NQ.ofFrac 419 12000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩)])⟩

private theorem cell166_ok : cell166.ok = true := by decide +kernel

def cell167 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 9835 32384), (NQ.ofFrac 12299 40480), (NQ.ofFrac 419 12000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 419 84000)), (.ofNQ (NQ.ofFrac 1 200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell167_ok : cell167.ok = true := by decide +kernel

def cell168 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell168_ok : cell168.ok = true := by decide +kernel

def cell169 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩)])⟩

private theorem cell169_ok : cell169.ok = true := by decide +kernel

def cell170 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 164437 24288000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 164437 24288000)), (.ofNQ (NQ.ofFrac 164437 24288000)), (.ofNQ (NQ.ofFrac 164437 24288000)), (.ofNQ (NQ.ofFrac 164437 24288000))⟩)])⟩

private theorem cell170_ok : cell170.ok = true := by decide +kernel

def cell171 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell171_ok : cell171.ok = true := by decide +kernel

def cell172 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 17 600), (NQ.ofFrac 43 1500), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩)])⟩

private theorem cell172_ok : cell172.ok = true := by decide +kernel

def cell173 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 43 1500), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell173_ok : cell173.ok = true := by decide +kernel

def cell174 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell174_ok : cell174.ok = true := by decide +kernel

def cell175 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell175_ok : cell175.ok = true := by decide +kernel

def cell176 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell176_ok : cell176.ok = true := by decide +kernel

def cell177 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell177_ok : cell177.ok = true := by decide +kernel

def cell178 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 10⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4831 303600)), (.ofNQ (NQ.ofFrac 9409 607200)), (.ofNQ (NQ.ofFrac 19639 1214400)), (.ofNQ (NQ.ofFrac 19133 1214400))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 13 3000)), (.ofNQ (NQ.ofFrac 23 5250))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 32669 3000000)), (.ofNQ (NQ.ofFrac 8257 750000))⟩),
    (.base (.physical 9), ⟨[9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 301 607200)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 917 1214400)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell178_ok : cell178.ok = true := by decide +kernel

def cell179 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9409 607200)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 19133 1214400)), (.ofNQ (NQ.ofFrac 31 2000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell179_ok : cell179.ok = true := by decide +kernel

def cell180 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 8413 750000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 8413 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell180_ok : cell180.ok = true := by decide +kernel

def cell181 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell181_ok : cell181.ok = true := by decide +kernel

def cell182 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 71 6250)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 71 6250))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 4 875)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 4 875))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩)])⟩

private theorem cell182_ok : cell182.ok = true := by decide +kernel

def cell183 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000))⟩),
    (.donor 6 (NQ.ofFrac 576069 56672000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 576069 56672000)), (.ofNQ (NQ.ofFrac 576069 56672000)), (.ofNQ (NQ.ofFrac 576069 56672000)), (.ofNQ (NQ.ofFrac 576069 56672000))⟩)])⟩

private theorem cell183_ok : cell183.ok = true := by decide +kernel

def cell184 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 0⟩, .shifted⟩

private theorem cell184_ok : cell184.ok = true := by decide +kernel

def cell185 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell185_ok : cell185.ok = true := by decide +kernel

def cell186 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell186_ok : cell186.ok = true := by decide +kernel

def cell187 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell187_ok : cell187.ok = true := by decide +kernel

def cell188 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 0⟩, .shifted⟩

private theorem cell188_ok : cell188.ok = true := by decide +kernel

def cell189 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell189_ok : cell189.ok = true := by decide +kernel

def cell190 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 103 3000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell190_ok : cell190.ok = true := by decide +kernel

def cell191 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 13 375), (NQ.ofFrac 209 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 209 12000))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 18601 1500000)), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 18601 1500000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 75031 6000000))⟩)])⟩

private theorem cell191_ok : cell191.ok = true := by decide +kernel

def cell192 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 49217 161920), (NQ.ofFrac 209 6000), (NQ.ofFrac 419 12000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 419 24000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 29749 2400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 150421 12000000))⟩)])⟩

private theorem cell192_ok : cell192.ok = true := by decide +kernel

def cell193 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 49217 161920), (NQ.ofFrac 419 12000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 419 24000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.donor 6 (NQ.ofFrac 723079 97152000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 723079 97152000)), (.ofNQ (NQ.ofFrac 723079 97152000)), (.ofNQ (NQ.ofFrac 723079 97152000)), (.ofNQ (NQ.ofFrac 723079 97152000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 150421 12000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell193_ok : cell193.ok = true := by decide +kernel

def cell194 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49217 161920), (NQ.ofFrac 24619 80960), (NQ.ofFrac 209 6000), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 209 12000)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 14839 1200000)), (.ofNQ (NQ.ofFrac 497 40000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 75031 6000000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell194_ok : cell194.ok = true := by decide +kernel

def cell195 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell195_ok : cell195.ok = true := by decide +kernel

def cell196 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩)])⟩

private theorem cell196_ok : cell196.ok = true := by decide +kernel

def cell197 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 330449 48576000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 330449 48576000)), (.ofNQ (NQ.ofFrac 330449 48576000)), (.ofNQ (NQ.ofFrac 330449 48576000)), (.ofNQ (NQ.ofFrac 330449 48576000))⟩)])⟩

private theorem cell197_ok : cell197.ok = true := by decide +kernel

def cell198 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 7 250), (NQ.ofFrac 17 600), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 17 1200))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 3043 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 17 3750))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 6103 600000))⟩)])⟩

private theorem cell198_ok : cell198.ok = true := by decide +kernel

def cell199 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 17 600), (NQ.ofFrac 43 1500), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 17 1200)), (.ofNQ (NQ.ofFrac 43 3000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 1207 120000)), (.ofNQ (NQ.ofFrac 3053 300000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 17 3750)), (.ofNQ (NQ.ofFrac 43 9375))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 6103 600000)), (.ofNQ (NQ.ofFrac 15437 1500000))⟩)])⟩

private theorem cell199_ok : cell199.ok = true := by decide +kernel

def cell200 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 49259 161920), (NQ.ofFrac 43 1500), (NQ.ofFrac 23 800), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 8257 800000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 8257 800000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 1633 160000)), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 1633 160000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 23 1600)), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 23 1600))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 23 5000)), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 23 5000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 8257 800000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 8257 800000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 8257 800000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 8257 800000))⟩)])⟩

private theorem cell200_ok : cell200.ok = true := by decide +kernel

def cell201 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 49259 161920), (NQ.ofFrac 23 800), (NQ.ofFrac 173 6000), 0⟩, .shifted⟩

private theorem cell201_ok : cell201.ok = true := by decide +kernel

def cell202 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 49259 161920), (NQ.ofFrac 7 23), (NQ.ofFrac 43 1500), (NQ.ofFrac 173 6000), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 62107 6000000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 62107 6000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 12283 1200000)), (.ofNQ (NQ.ofFrac 3053 300000)), (.ofNQ (NQ.ofFrac 12283 1200000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 173 12000)), (.ofNQ (NQ.ofFrac 43 3000)), (.ofNQ (NQ.ofFrac 173 12000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 173 37500)), (.ofNQ (NQ.ofFrac 43 9375)), (.ofNQ (NQ.ofFrac 173 37500))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 62107 6000000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 62107 6000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 62107 6000000)), (.ofNQ (NQ.ofFrac 15437 1500000)), (.ofNQ (NQ.ofFrac 62107 6000000))⟩)])⟩

private theorem cell202_ok : cell202.ok = true := by decide +kernel

def cell203 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 173 6000), (NQ.ofFrac 29 1000), 0⟩, .shifted⟩

private theorem cell203_ok : cell203.ok = true := by decide +kernel

def cell204 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 29 1000), (NQ.ofFrac 11 375), 0⟩, .shifted⟩

private theorem cell204_ok : cell204.ok = true := by decide +kernel

def cell205 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 11 375), (NQ.ofFrac 89 3000), 0⟩, .shifted⟩

private theorem cell205_ok : cell205.ok = true := by decide +kernel

def cell206 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 89 3000), (NQ.ofFrac 3 100), 0⟩, .shifted⟩

private theorem cell206_ok : cell206.ok = true := by decide +kernel

def cell207 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 3 100), (NQ.ofFrac 91 3000), 0⟩, .shifted⟩

private theorem cell207_ok : cell207.ok = true := by decide +kernel

def cell208 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 91 3000), (NQ.ofFrac 23 750), 0⟩, .shifted⟩

private theorem cell208_ok : cell208.ok = true := by decide +kernel

def cell209 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 23 750), (NQ.ofFrac 31 1000), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19133 1214400)), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 221 13800)), (.ofNQ (NQ.ofFrac 287 18400))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 23 5250)), (.ofNQ (NQ.ofFrac 31 7000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 8257 750000)), (.ofNQ (NQ.ofFrac 11129 1000000))⟩)])⟩

private theorem cell209_ok : cell209.ok = true := by decide +kernel

def cell210 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 31 1000), (NQ.ofFrac 47 1500), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 2000)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 287 18400)), (.ofNQ (NQ.ofFrac 47 3000))⟩),
    (.tripled 1 8 1, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 8413 750000)), (.ofNQ (NQ.ofFrac 5549 500000)), (.ofNQ (NQ.ofFrac 8413 750000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 31 7000)), (.ofNQ (NQ.ofFrac 47 10500))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 11129 1000000)), (.ofNQ (NQ.ofFrac 16873 1500000))⟩)])⟩

private theorem cell210_ok : cell210.ok = true := by decide +kernel

def cell211 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 47 1500), (NQ.ofFrac 19 600), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 47 3000)), (.ofNQ (NQ.ofFrac 19 1200))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 3337 300000)), (.ofNQ (NQ.ofFrac 1349 120000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 47 10500)), (.ofNQ (NQ.ofFrac 19 4200))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 16873 1500000)), (.ofNQ (NQ.ofFrac 6821 600000))⟩)])⟩

private theorem cell211_ok : cell211.ok = true := by decide +kernel

def cell212 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 19 600), (NQ.ofFrac 4 125), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 19 1200)), (.ofNQ (NQ.ofFrac 2 125))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 71 6250)), (.ofNQ (NQ.ofFrac 1349 120000)), (.ofNQ (NQ.ofFrac 71 6250))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 4 875)), (.ofNQ (NQ.ofFrac 19 4200)), (.ofNQ (NQ.ofFrac 4 875))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 6821 600000)), (.ofNQ (NQ.ofFrac 359 31250))⟩)])⟩

private theorem cell212_ok : cell212.ok = true := by decide +kernel

def cell213 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 4 125), (NQ.ofFrac 97 3000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 2 125)), (.ofNQ (NQ.ofFrac 97 6000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 359 31250)), (.ofNQ (NQ.ofFrac 34823 3000000))⟩),
    (.donor 6 (NQ.ofFrac 1647 161000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1647 161000)), (.ofNQ (NQ.ofFrac 1647 161000)), (.ofNQ (NQ.ofFrac 1647 161000)), (.ofNQ (NQ.ofFrac 1647 161000))⟩)])⟩

private theorem cell213_ok : cell213.ok = true := by decide +kernel

def cell214 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 97 3000), (NQ.ofFrac 49 1500), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 49 3000)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 49 3000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 49 3000)), (.ofNQ (NQ.ofFrac 97 6000)), (.ofNQ (NQ.ofFrac 49 3000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 17591 1500000)), (.ofNQ (NQ.ofFrac 34823 3000000)), (.ofNQ (NQ.ofFrac 17591 1500000))⟩),
    (.donor 6 (NQ.ofFrac 821 84000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 821 84000)), (.ofNQ (NQ.ofFrac 821 84000)), (.ofNQ (NQ.ofFrac 821 84000)), (.ofNQ (NQ.ofFrac 821 84000))⟩)])⟩

private theorem cell214_ok : cell214.ok = true := by decide +kernel

def cell215 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 49 1500), (NQ.ofFrac 33 1000), 0⟩, .shifted⟩

private theorem cell215_ok : cell215.ok = true := by decide +kernel

def cell216 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 33 1000), (NQ.ofFrac 1 30), 0⟩, .shifted⟩

private theorem cell216_ok : cell216.ok = true := by decide +kernel

def cell217 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 1 30), (NQ.ofFrac 101 3000), 0⟩, .shifted⟩

private theorem cell217_ok : cell217.ok = true := by decide +kernel

def cell218 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 101 3000), (NQ.ofFrac 17 500), 0⟩, .shifted⟩

private theorem cell218_ok : cell218.ok = true := by decide +kernel

def cell219 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 17 500), (NQ.ofFrac 103 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 17 1000)), (.ofNQ (NQ.ofFrac 103 6000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 6103 500000)), (.ofNQ (NQ.ofFrac 36977 3000000))⟩)])⟩

private theorem cell219_ok : cell219.ok = true := by decide +kernel

def cell220 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 103 3000), (NQ.ofFrac 13 375), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 103 6000)), (.ofNQ (NQ.ofFrac 13 750))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500)), (.ofNQ (NQ.ofFrac 18437 1500000)), (.ofNQ (NQ.ofFrac 2327 187500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 36977 3000000)), (.ofNQ (NQ.ofFrac 4667 375000))⟩)])⟩

private theorem cell220_ok : cell220.ok = true := by decide +kernel

def cell221 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 13 375), (NQ.ofFrac 7 200), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 13 750)), (.ofNQ (NQ.ofFrac 7 400))⟩),
    (.tripled 1 7 2, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 623 50000)), (.ofNQ (NQ.ofFrac 1157 93750)), (.ofNQ (NQ.ofFrac 623 50000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 4667 375000)), (.ofNQ (NQ.ofFrac 2513 200000))⟩)])⟩

private theorem cell221_ok : cell221.ok = true := by decide +kernel

def cell222 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 7 200), (NQ.ofFrac 53 1500), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 7 400)), (.ofNQ (NQ.ofFrac 53 3000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 497 40000)), (.ofNQ (NQ.ofFrac 3763 300000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 1 200)), (.ofNQ (NQ.ofFrac 53 10500))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 2513 200000)), (.ofNQ (NQ.ofFrac 19027 1500000))⟩)])⟩

private theorem cell222_ok : cell222.ok = true := by decide +kernel

def cell223 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 53 1500), (NQ.ofFrac 107 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 53 3000)), (.ofNQ (NQ.ofFrac 107 6000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000)), (.ofNQ (NQ.ofFrac 3763 300000)), (.ofNQ (NQ.ofFrac 7597 600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 53 10500)), (.ofNQ (NQ.ofFrac 107 21000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 19027 1500000)), (.ofNQ (NQ.ofFrac 38413 3000000))⟩)])⟩

private theorem cell223_ok : cell223.ok = true := by decide +kernel

def cell224 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 107 3000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 107 21000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 107 6000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 38413 3000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 3773 552000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3773 552000)), (.ofNQ (NQ.ofFrac 3773 552000)), (.ofNQ (NQ.ofFrac 3773 552000)), (.ofNQ (NQ.ofFrac 3773 552000))⟩)])⟩

private theorem cell224_ok : cell224.ok = true := by decide +kernel

def cell225 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 102277 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 102277 16192000)), (.ofNQ (NQ.ofFrac 102277 16192000)), (.ofNQ (NQ.ofFrac 102277 16192000)), (.ofNQ (NQ.ofFrac 102277 16192000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩)])⟩

private theorem cell225_ok : cell225.ok = true := by decide +kernel

def cell226 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩),
    (.donor 6 (NQ.ofFrac 19747 3238400) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19747 3238400)), (.ofNQ (NQ.ofFrac 19747 3238400)), (.ofNQ (NQ.ofFrac 19747 3238400)), (.ofNQ (NQ.ofFrac 19747 3238400))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩)])⟩

private theorem cell226_ok : cell226.ok = true := by decide +kernel

def cell227 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 0⟩, .shifted⟩

private theorem cell227_ok : cell227.ok = true := by decide +kernel

def cell228 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 0⟩, .shifted⟩

private theorem cell228_ok : cell228.ok = true := by decide +kernel

def cell229 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell229_ok : cell229.ok = true := by decide +kernel

def cell230 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell230_ok : cell230.ok = true := by decide +kernel

def cell231 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell231_ok : cell231.ok = true := by decide +kernel

def cell232 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 8⟩, (.dual [
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54209 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54209 4000000)), (.ofNQ (NQ.ofFrac 6821 500000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 151 8000)), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 151 8000)), (.ofNQ (NQ.ofFrac 19 1000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54209 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54209 4000000)), (.ofNQ (NQ.ofFrac 6821 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54209 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54209 4000000)), (.ofNQ (NQ.ofFrac 6821 500000))⟩),
    (.base (.physical 7), ⟨[7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3 11000)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 1077 2024000)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell232_ok : cell232.ok = true := by decide +kernel

def cell233 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩)])⟩

private theorem cell233_ok : cell233.ok = true := by decide +kernel

def cell234 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell234_ok : cell234.ok = true := by decide +kernel

def cell235 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩)])⟩

private theorem cell235_ok : cell235.ok = true := by decide +kernel

def cell236 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 133 440), (NQ.ofFrac 24493 80960), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250)), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩)])⟩

private theorem cell236_ok : cell236.ok = true := by decide +kernel

def cell237 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 51401 8096000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 51401 8096000)), (.ofNQ (NQ.ofFrac 51401 8096000)), (.ofNQ (NQ.ofFrac 51401 8096000)), (.ofNQ (NQ.ofFrac 51401 8096000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩)])⟩

private theorem cell237_ok : cell237.ok = true := by decide +kernel

def cell238 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩),
    (.donor 6 (NQ.ofFrac 4963 809600) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4963 809600)), (.ofNQ (NQ.ofFrac 4963 809600)), (.ofNQ (NQ.ofFrac 4963 809600)), (.ofNQ (NQ.ofFrac 4963 809600))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩)])⟩

private theorem cell238_ok : cell238.ok = true := by decide +kernel

def cell239 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩),
    (.donor 6 (NQ.ofFrac 47859 8096000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47859 8096000)), (.ofNQ (NQ.ofFrac 47859 8096000)), (.ofNQ (NQ.ofFrac 47859 8096000)), (.ofNQ (NQ.ofFrac 47859 8096000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩)])⟩

private theorem cell239_ok : cell239.ok = true := by decide +kernel

def cell240 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 0⟩, .shifted⟩

private theorem cell240_ok : cell240.ok = true := by decide +kernel

def cell241 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell241_ok : cell241.ok = true := by decide +kernel

def cell242 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell242_ok : cell242.ok = true := by decide +kernel

def cell243 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell243_ok : cell243.ok = true := by decide +kernel

def cell244 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell244_ok : cell244.ok = true := by decide +kernel

def cell245 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩)])⟩

private theorem cell245_ok : cell245.ok = true := by decide +kernel

def cell246 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell246_ok : cell246.ok = true := by decide +kernel

def cell247 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell247_ok : cell247.ok = true := by decide +kernel

def cell248 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 12257 40480), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250)), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩)])⟩

private theorem cell248_ok : cell248.ok = true := by decide +kernel

def cell249 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.donor 6 (NQ.ofFrac 103327 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 103327 16192000)), (.ofNQ (NQ.ofFrac 103327 16192000)), (.ofNQ (NQ.ofFrac 103327 16192000)), (.ofNQ (NQ.ofFrac 103327 16192000))⟩)])⟩

private theorem cell249_ok : cell249.ok = true := by decide +kernel

def cell250 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.donor 6 (NQ.ofFrac 19957 3238400) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19957 3238400)), (.ofNQ (NQ.ofFrac 19957 3238400)), (.ofNQ (NQ.ofFrac 19957 3238400)), (.ofNQ (NQ.ofFrac 19957 3238400))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell250_ok : cell250.ok = true := by decide +kernel

def cell251 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩),
    (.donor 6 (NQ.ofFrac 96243 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 96243 16192000)), (.ofNQ (NQ.ofFrac 96243 16192000)), (.ofNQ (NQ.ofFrac 96243 16192000)), (.ofNQ (NQ.ofFrac 96243 16192000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩)])⟩

private theorem cell251_ok : cell251.ok = true := by decide +kernel

def cell252 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 0⟩, .shifted⟩

private theorem cell252_ok : cell252.ok = true := by decide +kernel

def cell253 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell253_ok : cell253.ok = true := by decide +kernel

def cell254 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell254_ok : cell254.ok = true := by decide +kernel

def cell255 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell255_ok : cell255.ok = true := by decide +kernel

def cell256 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell256_ok : cell256.ok = true := by decide +kernel

def cell257 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩)])⟩

private theorem cell257_ok : cell257.ok = true := by decide +kernel

def cell258 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell258_ok : cell258.ok = true := by decide +kernel

def cell259 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell259_ok : cell259.ok = true := by decide +kernel

def cell260 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4907 16192), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250)), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell260_ok : cell260.ok = true := by decide +kernel

def cell261 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.donor 6 (NQ.ofFrac 25963 4048000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 25963 4048000)), (.ofNQ (NQ.ofFrac 25963 4048000)), (.ofNQ (NQ.ofFrac 25963 4048000)), (.ofNQ (NQ.ofFrac 25963 4048000))⟩)])⟩

private theorem cell261_ok : cell261.ok = true := by decide +kernel

def cell262 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.donor 6 (NQ.ofFrac 10031 1619200) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10031 1619200)), (.ofNQ (NQ.ofFrac 10031 1619200)), (.ofNQ (NQ.ofFrac 10031 1619200)), (.ofNQ (NQ.ofFrac 10031 1619200))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell262_ok : cell262.ok = true := by decide +kernel

def cell263 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩),
    (.donor 6 (NQ.ofFrac 189 31625) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 189 31625)), (.ofNQ (NQ.ofFrac 189 31625)), (.ofNQ (NQ.ofFrac 189 31625)), (.ofNQ (NQ.ofFrac 189 31625))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩)])⟩

private theorem cell263_ok : cell263.ok = true := by decide +kernel

def cell264 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 0⟩, .shifted⟩

private theorem cell264_ok : cell264.ok = true := by decide +kernel

def cell265 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell265_ok : cell265.ok = true := by decide +kernel

def cell266 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell266_ok : cell266.ok = true := by decide +kernel

def cell267 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell267_ok : cell267.ok = true := by decide +kernel

def cell268 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell268_ok : cell268.ok = true := by decide +kernel

def cell269 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩)])⟩

private theorem cell269_ok : cell269.ok = true := by decide +kernel

def cell270 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell270_ok : cell270.ok = true := by decide +kernel

def cell271 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell271_ok : cell271.ok = true := by decide +kernel

def cell272 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 6139 20240), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250)), (.ofNQ (NQ.ofFrac 31 5000)), (.ofNQ (NQ.ofFrac 39 6250))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell272_ok : cell272.ok = true := by decide +kernel

def cell273 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.donor 6 (NQ.ofFrac 104377 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 104377 16192000)), (.ofNQ (NQ.ofFrac 104377 16192000)), (.ofNQ (NQ.ofFrac 104377 16192000)), (.ofNQ (NQ.ofFrac 104377 16192000))⟩)])⟩

private theorem cell273_ok : cell273.ok = true := by decide +kernel

def cell274 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.donor 6 (NQ.ofFrac 20167 3238400) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 20167 3238400)), (.ofNQ (NQ.ofFrac 20167 3238400)), (.ofNQ (NQ.ofFrac 20167 3238400)), (.ofNQ (NQ.ofFrac 20167 3238400))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell274_ok : cell274.ok = true := by decide +kernel

def cell275 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩),
    (.donor 6 (NQ.ofFrac 97293 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 97293 16192000)), (.ofNQ (NQ.ofFrac 97293 16192000)), (.ofNQ (NQ.ofFrac 97293 16192000)), (.ofNQ (NQ.ofFrac 97293 16192000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩)])⟩

private theorem cell275_ok : cell275.ok = true := by decide +kernel

def cell276 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 0⟩, .shifted⟩

private theorem cell276_ok : cell276.ok = true := by decide +kernel

def cell277 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell277_ok : cell277.ok = true := by decide +kernel

def cell278 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell278_ok : cell278.ok = true := by decide +kernel

def cell279 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell279_ok : cell279.ok = true := by decide +kernel

def cell280 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell280_ok : cell280.ok = true := by decide +kernel

def cell281 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 19 1000)), (.ofNQ (NQ.ofFrac 153 8000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 6821 500000)), (.ofNQ (NQ.ofFrac 54927 4000000))⟩)])⟩

private theorem cell281_ok : cell281.ok = true := by decide +kernel

def cell282 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell282_ok : cell282.ok = true := by decide +kernel

def cell283 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell283_ok : cell283.ok = true := by decide +kernel

def cell284 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 24577 80960), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell284_ok : cell284.ok = true := by decide +kernel

def cell285 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 52451 8096000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 52451 8096000)), (.ofNQ (NQ.ofFrac 52451 8096000)), (.ofNQ (NQ.ofFrac 52451 8096000)), (.ofNQ (NQ.ofFrac 52451 8096000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩)])⟩

private theorem cell285_ok : cell285.ok = true := by decide +kernel

def cell286 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.donor 6 (NQ.ofFrac 1267 202400) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1267 202400)), (.ofNQ (NQ.ofFrac 1267 202400)), (.ofNQ (NQ.ofFrac 1267 202400)), (.ofNQ (NQ.ofFrac 1267 202400))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell286_ok : cell286.ok = true := by decide +kernel

def cell287 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩),
    (.donor 6 (NQ.ofFrac 48909 8096000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 48909 8096000)), (.ofNQ (NQ.ofFrac 48909 8096000)), (.ofNQ (NQ.ofFrac 48909 8096000)), (.ofNQ (NQ.ofFrac 48909 8096000))⟩)])⟩

private theorem cell287_ok : cell287.ok = true := by decide +kernel

def cell288 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩),
    (.donor 6 (NQ.ofFrac 23569 4048000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23569 4048000)), (.ofNQ (NQ.ofFrac 23569 4048000)), (.ofNQ (NQ.ofFrac 23569 4048000)), (.ofNQ (NQ.ofFrac 23569 4048000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 37 7000))⟩)])⟩

private theorem cell288_ok : cell288.ok = true := by decide +kernel

def cell289 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell289_ok : cell289.ok = true := by decide +kernel

def cell290 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell290_ok : cell290.ok = true := by decide +kernel

def cell291 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell291_ok : cell291.ok = true := by decide +kernel

def cell292 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell292_ok : cell292.ok = true := by decide +kernel

def cell293 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 0⟩, .shifted⟩

private theorem cell293_ok : cell293.ok = true := by decide +kernel

def cell294 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell294_ok : cell294.ok = true := by decide +kernel

def cell295 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell295_ok : cell295.ok = true := by decide +kernel

def cell296 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 12299 40480), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell296_ok : cell296.ok = true := by decide +kernel

def cell297 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 105427 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 105427 16192000)), (.ofNQ (NQ.ofFrac 105427 16192000)), (.ofNQ (NQ.ofFrac 105427 16192000)), (.ofNQ (NQ.ofFrac 105427 16192000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩)])⟩

private theorem cell297_ok : cell297.ok = true := by decide +kernel

def cell298 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 20377 3238400) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 20377 3238400)), (.ofNQ (NQ.ofFrac 20377 3238400)), (.ofNQ (NQ.ofFrac 20377 3238400)), (.ofNQ (NQ.ofFrac 20377 3238400))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell298_ok : cell298.ok = true := by decide +kernel

def cell299 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩),
    (.donor 6 (NQ.ofFrac 98343 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 98343 16192000)), (.ofNQ (NQ.ofFrac 98343 16192000)), (.ofNQ (NQ.ofFrac 98343 16192000)), (.ofNQ (NQ.ofFrac 98343 16192000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩)])⟩

private theorem cell299_ok : cell299.ok = true := by decide +kernel

def cell300 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩),
    (.donor 6 (NQ.ofFrac 94801 16192000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 94801 16192000)), (.ofNQ (NQ.ofFrac 94801 16192000)), (.ofNQ (NQ.ofFrac 94801 16192000)), (.ofNQ (NQ.ofFrac 94801 16192000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 37 7000))⟩)])⟩

private theorem cell300_ok : cell300.ok = true := by decide +kernel

def cell301 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell301_ok : cell301.ok = true := by decide +kernel

def cell302 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell302_ok : cell302.ok = true := by decide +kernel

def cell303 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell303_ok : cell303.ok = true := by decide +kernel

def cell304 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell304_ok : cell304.ok = true := by decide +kernel

def cell305 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 0⟩, .shifted⟩

private theorem cell305_ok : cell305.ok = true := by decide +kernel

def cell306 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell306_ok : cell306.ok = true := by decide +kernel

def cell307 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 13783 1000000)), (.ofNQ (NQ.ofFrac 5549 400000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell307_ok : cell307.ok = true := by decide +kernel

def cell308 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 24619 80960), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell308_ok : cell308.ok = true := by decide +kernel

def cell309 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 9 250), (NQ.ofFrac 29 800), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 29 5600))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 29 1600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 10411 800000))⟩),
    (.donor 6 (NQ.ofFrac 301 46000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 301 46000)), (.ofNQ (NQ.ofFrac 301 46000)), (.ofNQ (NQ.ofFrac 301 46000)), (.ofNQ (NQ.ofFrac 301 46000))⟩)])⟩

private theorem cell309_ok : cell309.ok = true := by decide +kernel

def cell310 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 29 800), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 29 5600)), (.ofNQ (NQ.ofFrac 73 14000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 10411 800000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 29 1600)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.donor 6 (NQ.ofFrac 931 147200) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 931 147200)), (.ofNQ (NQ.ofFrac 931 147200)), (.ofNQ (NQ.ofFrac 931 147200)), (.ofNQ (NQ.ofFrac 931 147200))⟩)])⟩

private theorem cell310_ok : cell310.ok = true := by decide +kernel

def cell311 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 73 2000), (NQ.ofFrac 147 4000), 8⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 147 8000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 52773 4000000))⟩),
    (.donor 6 (NQ.ofFrac 2247 368000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2247 368000)), (.ofNQ (NQ.ofFrac 2247 368000)), (.ofNQ (NQ.ofFrac 2247 368000)), (.ofNQ (NQ.ofFrac 2247 368000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 21 4000))⟩)])⟩

private theorem cell311_ok : cell311.ok = true := by decide +kernel

def cell312 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 147 4000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 21 4000)), (.ofNQ (NQ.ofFrac 37 7000))⟩),
    (.donor 6 (NQ.ofFrac 4333 736000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4333 736000)), (.ofNQ (NQ.ofFrac 4333 736000)), (.ofNQ (NQ.ofFrac 4333 736000)), (.ofNQ (NQ.ofFrac 4333 736000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 147 8000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 52773 4000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩)])⟩

private theorem cell312_ok : cell312.ok = true := by decide +kernel

def cell313 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 37 1000), (NQ.ofFrac 149 4000), 0⟩, .shifted⟩

private theorem cell313_ok : cell313.ok = true := by decide +kernel

def cell314 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 149 4000), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell314_ok : cell314.ok = true := by decide +kernel

def cell315 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 3 80), (NQ.ofFrac 151 4000), 0⟩, .shifted⟩

private theorem cell315_ok : cell315.ok = true := by decide +kernel

def cell316 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 151 4000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell316_ok : cell316.ok = true := by decide +kernel

def cell317 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 19 500), (NQ.ofFrac 153 4000), 0⟩, .shifted⟩

private theorem cell317_ok : cell317.ok = true := by decide +kernel

def cell318 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 153 4000), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 153 8000)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 54927 4000000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell318_ok : cell318.ok = true := by decide +kernel

def cell319 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 77 2000), (NQ.ofFrac 31 800), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 31 1600))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 11129 800000))⟩)])⟩

private theorem cell319_ok : cell319.ok = true := by decide +kernel

def cell320 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 7 23), (NQ.ofFrac 31 800), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 31 1600)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 5549 400000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 11129 800000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell320_ok : cell320.ok = true := by decide +kernel

def slab0 : UpperSlab :=
  ⟨(NQ.ofFrac 133 440), (NQ.ofFrac 9793 32384),
    [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7,
    cell8, cell9, cell10, cell11, cell12, cell13, cell14, cell15,
    cell16, cell17, cell18, cell19, cell20, cell21, cell23, cell24,
    cell25, cell26, cell225, cell226, cell227, cell228, cell229, cell230,
    cell231, cell232, cell233, cell234, cell235, cell236]⟩

private theorem slab0_ok : slab0.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab0, List.all_cons, List.all_nil, cell0_ok, cell1_ok, cell2_ok, cell3_ok, cell4_ok, cell5_ok, cell6_ok, cell7_ok,
    cell8_ok, cell9_ok, cell10_ok, cell11_ok, cell12_ok, cell13_ok, cell14_ok, cell15_ok,
    cell16_ok, cell17_ok, cell18_ok, cell19_ok, cell20_ok, cell21_ok, cell23_ok, cell24_ok,
    cell25_ok, cell26_ok, cell225_ok, cell226_ok, cell227_ok, cell228_ok, cell229_ok, cell230_ok,
    cell231_ok, cell232_ok, cell233_ok, cell234_ok, cell235_ok, cell236_ok, Bool.true_and]
  · decide +kernel

def slab1 : UpperSlab :=
  ⟨(NQ.ofFrac 9793 32384), (NQ.ofFrac 24493 80960),
    [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7,
    cell8, cell9, cell10, cell11, cell12, cell13, cell14, cell15,
    cell16, cell17, cell18, cell19, cell22, cell23, cell24, cell25,
    cell26, cell225, cell226, cell227, cell228, cell229, cell230, cell231,
    cell232, cell233, cell234, cell235, cell236]⟩

private theorem slab1_ok : slab1.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab1, List.all_cons, List.all_nil, cell0_ok, cell1_ok, cell2_ok, cell3_ok, cell4_ok, cell5_ok, cell6_ok, cell7_ok,
    cell8_ok, cell9_ok, cell10_ok, cell11_ok, cell12_ok, cell13_ok, cell14_ok, cell15_ok,
    cell16_ok, cell17_ok, cell18_ok, cell19_ok, cell22_ok, cell23_ok, cell24_ok, cell25_ok,
    cell26_ok, cell225_ok, cell226_ok, cell227_ok, cell228_ok, cell229_ok, cell230_ok, cell231_ok,
    cell232_ok, cell233_ok, cell234_ok, cell235_ok, cell236_ok, Bool.true_and]
  · decide +kernel

def slab2 : UpperSlab :=
  ⟨(NQ.ofFrac 24493 80960), (NQ.ofFrac 49007 161920),
    [cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34,
    cell35, cell36, cell37, cell38, cell39, cell40, cell41, cell42,
    cell43, cell44, cell45, cell46, cell47, cell48, cell49, cell52,
    cell53, cell54, cell55, cell237, cell238, cell239, cell240, cell241,
    cell242, cell243, cell244, cell245, cell246, cell247, cell248]⟩

private theorem slab2_ok : slab2.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab2, List.all_cons, List.all_nil, cell27_ok, cell28_ok, cell29_ok, cell30_ok, cell31_ok, cell32_ok, cell33_ok, cell34_ok,
    cell35_ok, cell36_ok, cell37_ok, cell38_ok, cell39_ok, cell40_ok, cell41_ok, cell42_ok,
    cell43_ok, cell44_ok, cell45_ok, cell46_ok, cell47_ok, cell48_ok, cell49_ok, cell52_ok,
    cell53_ok, cell54_ok, cell55_ok, cell237_ok, cell238_ok, cell239_ok, cell240_ok, cell241_ok,
    cell242_ok, cell243_ok, cell244_ok, cell245_ok, cell246_ok, cell247_ok, cell248_ok, Bool.true_and]
  · decide +kernel

def slab3 : UpperSlab :=
  ⟨(NQ.ofFrac 49007 161920), (NQ.ofFrac 12257 40480),
    [cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34,
    cell35, cell36, cell37, cell38, cell39, cell40, cell41, cell42,
    cell43, cell44, cell45, cell46, cell47, cell48, cell50, cell51,
    cell52, cell53, cell54, cell55, cell237, cell238, cell239, cell240,
    cell241, cell242, cell243, cell244, cell245, cell246, cell247, cell248]⟩

private theorem slab3_ok : slab3.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab3, List.all_cons, List.all_nil, cell27_ok, cell28_ok, cell29_ok, cell30_ok, cell31_ok, cell32_ok, cell33_ok, cell34_ok,
    cell35_ok, cell36_ok, cell37_ok, cell38_ok, cell39_ok, cell40_ok, cell41_ok, cell42_ok,
    cell43_ok, cell44_ok, cell45_ok, cell46_ok, cell47_ok, cell48_ok, cell50_ok, cell51_ok,
    cell52_ok, cell53_ok, cell54_ok, cell55_ok, cell237_ok, cell238_ok, cell239_ok, cell240_ok,
    cell241_ok, cell242_ok, cell243_ok, cell244_ok, cell245_ok, cell246_ok, cell247_ok, cell248_ok, Bool.true_and]
  · decide +kernel

def slab4 : UpperSlab :=
  ⟨(NQ.ofFrac 12257 40480), (NQ.ofFrac 4459 14720),
    [cell56, cell57, cell58, cell59, cell60, cell61, cell62, cell63,
    cell64, cell65, cell66, cell67, cell68, cell69, cell70, cell71,
    cell72, cell73, cell74, cell75, cell76, cell77, cell78, cell81,
    cell82, cell83, cell84, cell249, cell250, cell251, cell252, cell253,
    cell254, cell255, cell256, cell257, cell258, cell259, cell260]⟩

private theorem slab4_ok : slab4.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab4, List.all_cons, List.all_nil, cell56_ok, cell57_ok, cell58_ok, cell59_ok, cell60_ok, cell61_ok, cell62_ok, cell63_ok,
    cell64_ok, cell65_ok, cell66_ok, cell67_ok, cell68_ok, cell69_ok, cell70_ok, cell71_ok,
    cell72_ok, cell73_ok, cell74_ok, cell75_ok, cell76_ok, cell77_ok, cell78_ok, cell81_ok,
    cell82_ok, cell83_ok, cell84_ok, cell249_ok, cell250_ok, cell251_ok, cell252_ok, cell253_ok,
    cell254_ok, cell255_ok, cell256_ok, cell257_ok, cell258_ok, cell259_ok, cell260_ok, Bool.true_and]
  · decide +kernel

def slab5 : UpperSlab :=
  ⟨(NQ.ofFrac 4459 14720), (NQ.ofFrac 4907 16192),
    [cell56, cell57, cell58, cell59, cell60, cell61, cell62, cell63,
    cell64, cell65, cell66, cell67, cell68, cell69, cell70, cell71,
    cell72, cell73, cell74, cell75, cell76, cell79, cell80, cell81,
    cell82, cell83, cell84, cell249, cell250, cell251, cell252, cell253,
    cell254, cell255, cell256, cell257, cell258, cell259, cell260]⟩

private theorem slab5_ok : slab5.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab5, List.all_cons, List.all_nil, cell56_ok, cell57_ok, cell58_ok, cell59_ok, cell60_ok, cell61_ok, cell62_ok, cell63_ok,
    cell64_ok, cell65_ok, cell66_ok, cell67_ok, cell68_ok, cell69_ok, cell70_ok, cell71_ok,
    cell72_ok, cell73_ok, cell74_ok, cell75_ok, cell76_ok, cell79_ok, cell80_ok, cell81_ok,
    cell82_ok, cell83_ok, cell84_ok, cell249_ok, cell250_ok, cell251_ok, cell252_ok, cell253_ok,
    cell254_ok, cell255_ok, cell256_ok, cell257_ok, cell258_ok, cell259_ok, cell260_ok, Bool.true_and]
  · decide +kernel

def slab6 : UpperSlab :=
  ⟨(NQ.ofFrac 4907 16192), (NQ.ofFrac 98161 323840),
    [cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92,
    cell93, cell94, cell95, cell96, cell97, cell98, cell99, cell100,
    cell101, cell102, cell103, cell104, cell105, cell106, cell107, cell108,
    cell111, cell112, cell113, cell114, cell261, cell262, cell263, cell264,
    cell265, cell266, cell267, cell268, cell269, cell270, cell271, cell272]⟩

private theorem slab6_ok : slab6.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab6, List.all_cons, List.all_nil, cell85_ok, cell86_ok, cell87_ok, cell88_ok, cell89_ok, cell90_ok, cell91_ok, cell92_ok,
    cell93_ok, cell94_ok, cell95_ok, cell96_ok, cell97_ok, cell98_ok, cell99_ok, cell100_ok,
    cell101_ok, cell102_ok, cell103_ok, cell104_ok, cell105_ok, cell106_ok, cell107_ok, cell108_ok,
    cell111_ok, cell112_ok, cell113_ok, cell114_ok, cell261_ok, cell262_ok, cell263_ok, cell264_ok,
    cell265_ok, cell266_ok, cell267_ok, cell268_ok, cell269_ok, cell270_ok, cell271_ok, cell272_ok, Bool.true_and]
  · decide +kernel

def slab7 : UpperSlab :=
  ⟨(NQ.ofFrac 98161 323840), (NQ.ofFrac 49091 161920),
    [cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92,
    cell93, cell94, cell95, cell96, cell97, cell98, cell99, cell100,
    cell101, cell102, cell103, cell104, cell105, cell106, cell109, cell111,
    cell112, cell113, cell114, cell261, cell262, cell263, cell264, cell265,
    cell266, cell267, cell268, cell269, cell270, cell271, cell272]⟩

private theorem slab7_ok : slab7.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab7, List.all_cons, List.all_nil, cell85_ok, cell86_ok, cell87_ok, cell88_ok, cell89_ok, cell90_ok, cell91_ok, cell92_ok,
    cell93_ok, cell94_ok, cell95_ok, cell96_ok, cell97_ok, cell98_ok, cell99_ok, cell100_ok,
    cell101_ok, cell102_ok, cell103_ok, cell104_ok, cell105_ok, cell106_ok, cell109_ok, cell111_ok,
    cell112_ok, cell113_ok, cell114_ok, cell261_ok, cell262_ok, cell263_ok, cell264_ok, cell265_ok,
    cell266_ok, cell267_ok, cell268_ok, cell269_ok, cell270_ok, cell271_ok, cell272_ok, Bool.true_and]
  · decide +kernel

def slab8 : UpperSlab :=
  ⟨(NQ.ofFrac 49091 161920), (NQ.ofFrac 6139 20240),
    [cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92,
    cell93, cell94, cell95, cell96, cell97, cell98, cell99, cell100,
    cell101, cell102, cell103, cell104, cell105, cell110, cell111, cell112,
    cell113, cell114, cell261, cell262, cell263, cell264, cell265, cell266,
    cell267, cell268, cell269, cell270, cell271, cell272]⟩

private theorem slab8_ok : slab8.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab8, List.all_cons, List.all_nil, cell85_ok, cell86_ok, cell87_ok, cell88_ok, cell89_ok, cell90_ok, cell91_ok, cell92_ok,
    cell93_ok, cell94_ok, cell95_ok, cell96_ok, cell97_ok, cell98_ok, cell99_ok, cell100_ok,
    cell101_ok, cell102_ok, cell103_ok, cell104_ok, cell105_ok, cell110_ok, cell111_ok, cell112_ok,
    cell113_ok, cell114_ok, cell261_ok, cell262_ok, cell263_ok, cell264_ok, cell265_ok, cell266_ok,
    cell267_ok, cell268_ok, cell269_ok, cell270_ok, cell271_ok, cell272_ok, Bool.true_and]
  · decide +kernel

def slab9 : UpperSlab :=
  ⟨(NQ.ofFrac 6139 20240), (NQ.ofFrac 49133 161920),
    [cell115, cell116, cell117, cell118, cell119, cell120, cell121, cell122,
    cell123, cell124, cell125, cell126, cell127, cell128, cell129, cell130,
    cell131, cell132, cell133, cell134, cell135, cell136, cell140, cell141,
    cell142, cell273, cell274, cell275, cell276, cell277, cell278, cell279,
    cell280, cell281, cell282, cell283, cell284]⟩

private theorem slab9_ok : slab9.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab9, List.all_cons, List.all_nil, cell115_ok, cell116_ok, cell117_ok, cell118_ok, cell119_ok, cell120_ok, cell121_ok, cell122_ok,
    cell123_ok, cell124_ok, cell125_ok, cell126_ok, cell127_ok, cell128_ok, cell129_ok, cell130_ok,
    cell131_ok, cell132_ok, cell133_ok, cell134_ok, cell135_ok, cell136_ok, cell140_ok, cell141_ok,
    cell142_ok, cell273_ok, cell274_ok, cell275_ok, cell276_ok, cell277_ok, cell278_ok, cell279_ok,
    cell280_ok, cell281_ok, cell282_ok, cell283_ok, cell284_ok, Bool.true_and]
  · decide +kernel

def slab10 : UpperSlab :=
  ⟨(NQ.ofFrac 49133 161920), (NQ.ofFrac 98287 323840),
    [cell115, cell116, cell117, cell118, cell119, cell120, cell121, cell122,
    cell123, cell124, cell125, cell126, cell127, cell128, cell129, cell130,
    cell131, cell132, cell133, cell134, cell135, cell137, cell139, cell140,
    cell141, cell142, cell273, cell274, cell275, cell276, cell277, cell278,
    cell279, cell280, cell281, cell282, cell283, cell284]⟩

private theorem slab10_ok : slab10.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab10, List.all_cons, List.all_nil, cell115_ok, cell116_ok, cell117_ok, cell118_ok, cell119_ok, cell120_ok, cell121_ok, cell122_ok,
    cell123_ok, cell124_ok, cell125_ok, cell126_ok, cell127_ok, cell128_ok, cell129_ok, cell130_ok,
    cell131_ok, cell132_ok, cell133_ok, cell134_ok, cell135_ok, cell137_ok, cell139_ok, cell140_ok,
    cell141_ok, cell142_ok, cell273_ok, cell274_ok, cell275_ok, cell276_ok, cell277_ok, cell278_ok,
    cell279_ok, cell280_ok, cell281_ok, cell282_ok, cell283_ok, cell284_ok, Bool.true_and]
  · decide +kernel

def slab11 : UpperSlab :=
  ⟨(NQ.ofFrac 98287 323840), (NQ.ofFrac 24577 80960),
    [cell115, cell116, cell117, cell118, cell119, cell120, cell121, cell122,
    cell123, cell124, cell125, cell126, cell127, cell128, cell129, cell130,
    cell131, cell132, cell133, cell134, cell135, cell138, cell139, cell140,
    cell141, cell142, cell273, cell274, cell275, cell276, cell277, cell278,
    cell279, cell280, cell281, cell282, cell283, cell284]⟩

private theorem slab11_ok : slab11.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab11, List.all_cons, List.all_nil, cell115_ok, cell116_ok, cell117_ok, cell118_ok, cell119_ok, cell120_ok, cell121_ok, cell122_ok,
    cell123_ok, cell124_ok, cell125_ok, cell126_ok, cell127_ok, cell128_ok, cell129_ok, cell130_ok,
    cell131_ok, cell132_ok, cell133_ok, cell134_ok, cell135_ok, cell138_ok, cell139_ok, cell140_ok,
    cell141_ok, cell142_ok, cell273_ok, cell274_ok, cell275_ok, cell276_ok, cell277_ok, cell278_ok,
    cell279_ok, cell280_ok, cell281_ok, cell282_ok, cell283_ok, cell284_ok, Bool.true_and]
  · decide +kernel

def slab12 : UpperSlab :=
  ⟨(NQ.ofFrac 24577 80960), (NQ.ofFrac 9835 32384),
    [cell143, cell144, cell145, cell146, cell147, cell148, cell149, cell150,
    cell151, cell152, cell153, cell154, cell155, cell156, cell157, cell158,
    cell159, cell160, cell161, cell162, cell163, cell164, cell165, cell168,
    cell169, cell170, cell285, cell286, cell287, cell288, cell289, cell290,
    cell291, cell292, cell293, cell294, cell295, cell296]⟩

private theorem slab12_ok : slab12.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab12, List.all_cons, List.all_nil, cell143_ok, cell144_ok, cell145_ok, cell146_ok, cell147_ok, cell148_ok, cell149_ok, cell150_ok,
    cell151_ok, cell152_ok, cell153_ok, cell154_ok, cell155_ok, cell156_ok, cell157_ok, cell158_ok,
    cell159_ok, cell160_ok, cell161_ok, cell162_ok, cell163_ok, cell164_ok, cell165_ok, cell168_ok,
    cell169_ok, cell170_ok, cell285_ok, cell286_ok, cell287_ok, cell288_ok, cell289_ok, cell290_ok,
    cell291_ok, cell292_ok, cell293_ok, cell294_ok, cell295_ok, cell296_ok, Bool.true_and]
  · decide +kernel

def slab13 : UpperSlab :=
  ⟨(NQ.ofFrac 9835 32384), (NQ.ofFrac 12299 40480),
    [cell143, cell144, cell145, cell146, cell147, cell148, cell149, cell150,
    cell151, cell152, cell153, cell154, cell155, cell156, cell157, cell158,
    cell159, cell160, cell161, cell162, cell163, cell166, cell167, cell168,
    cell169, cell170, cell285, cell286, cell287, cell288, cell289, cell290,
    cell291, cell292, cell293, cell294, cell295, cell296]⟩

private theorem slab13_ok : slab13.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab13, List.all_cons, List.all_nil, cell143_ok, cell144_ok, cell145_ok, cell146_ok, cell147_ok, cell148_ok, cell149_ok, cell150_ok,
    cell151_ok, cell152_ok, cell153_ok, cell154_ok, cell155_ok, cell156_ok, cell157_ok, cell158_ok,
    cell159_ok, cell160_ok, cell161_ok, cell162_ok, cell163_ok, cell166_ok, cell167_ok, cell168_ok,
    cell169_ok, cell170_ok, cell285_ok, cell286_ok, cell287_ok, cell288_ok, cell289_ok, cell290_ok,
    cell291_ok, cell292_ok, cell293_ok, cell294_ok, cell295_ok, cell296_ok, Bool.true_and]
  · decide +kernel

def slab14 : UpperSlab :=
  ⟨(NQ.ofFrac 12299 40480), (NQ.ofFrac 49217 161920),
    [cell171, cell172, cell173, cell174, cell175, cell176, cell177, cell178,
    cell179, cell180, cell181, cell182, cell183, cell184, cell185, cell186,
    cell187, cell188, cell189, cell190, cell191, cell192, cell193, cell195,
    cell196, cell197, cell297, cell298, cell299, cell300, cell301, cell302,
    cell303, cell304, cell305, cell306, cell307, cell308]⟩

private theorem slab14_ok : slab14.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab14, List.all_cons, List.all_nil, cell171_ok, cell172_ok, cell173_ok, cell174_ok, cell175_ok, cell176_ok, cell177_ok, cell178_ok,
    cell179_ok, cell180_ok, cell181_ok, cell182_ok, cell183_ok, cell184_ok, cell185_ok, cell186_ok,
    cell187_ok, cell188_ok, cell189_ok, cell190_ok, cell191_ok, cell192_ok, cell193_ok, cell195_ok,
    cell196_ok, cell197_ok, cell297_ok, cell298_ok, cell299_ok, cell300_ok, cell301_ok, cell302_ok,
    cell303_ok, cell304_ok, cell305_ok, cell306_ok, cell307_ok, cell308_ok, Bool.true_and]
  · decide +kernel

def slab15 : UpperSlab :=
  ⟨(NQ.ofFrac 49217 161920), (NQ.ofFrac 24619 80960),
    [cell171, cell172, cell173, cell174, cell175, cell176, cell177, cell178,
    cell179, cell180, cell181, cell182, cell183, cell184, cell185, cell186,
    cell187, cell188, cell189, cell190, cell191, cell194, cell195, cell196,
    cell197, cell297, cell298, cell299, cell300, cell301, cell302, cell303,
    cell304, cell305, cell306, cell307, cell308]⟩

private theorem slab15_ok : slab15.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab15, List.all_cons, List.all_nil, cell171_ok, cell172_ok, cell173_ok, cell174_ok, cell175_ok, cell176_ok, cell177_ok, cell178_ok,
    cell179_ok, cell180_ok, cell181_ok, cell182_ok, cell183_ok, cell184_ok, cell185_ok, cell186_ok,
    cell187_ok, cell188_ok, cell189_ok, cell190_ok, cell191_ok, cell194_ok, cell195_ok, cell196_ok,
    cell197_ok, cell297_ok, cell298_ok, cell299_ok, cell300_ok, cell301_ok, cell302_ok, cell303_ok,
    cell304_ok, cell305_ok, cell306_ok, cell307_ok, cell308_ok, Bool.true_and]
  · decide +kernel

def slab16 : UpperSlab :=
  ⟨(NQ.ofFrac 24619 80960), (NQ.ofFrac 49259 161920),
    [cell198, cell199, cell200, cell201, cell203, cell204, cell205, cell206,
    cell207, cell208, cell209, cell210, cell211, cell212, cell213, cell214,
    cell215, cell216, cell217, cell218, cell219, cell220, cell221, cell222,
    cell223, cell224, cell309, cell310, cell311, cell312, cell313, cell314,
    cell315, cell316, cell317, cell318, cell319, cell320]⟩

private theorem slab16_ok : slab16.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab16, List.all_cons, List.all_nil, cell198_ok, cell199_ok, cell200_ok, cell201_ok, cell203_ok, cell204_ok, cell205_ok, cell206_ok,
    cell207_ok, cell208_ok, cell209_ok, cell210_ok, cell211_ok, cell212_ok, cell213_ok, cell214_ok,
    cell215_ok, cell216_ok, cell217_ok, cell218_ok, cell219_ok, cell220_ok, cell221_ok, cell222_ok,
    cell223_ok, cell224_ok, cell309_ok, cell310_ok, cell311_ok, cell312_ok, cell313_ok, cell314_ok,
    cell315_ok, cell316_ok, cell317_ok, cell318_ok, cell319_ok, cell320_ok, Bool.true_and]
  · decide +kernel

def slab17 : UpperSlab :=
  ⟨(NQ.ofFrac 49259 161920), (NQ.ofFrac 7 23),
    [cell198, cell199, cell202, cell203, cell204, cell205, cell206, cell207,
    cell208, cell209, cell210, cell211, cell212, cell213, cell214, cell215,
    cell216, cell217, cell218, cell219, cell220, cell221, cell222, cell223,
    cell224, cell309, cell310, cell311, cell312, cell313, cell314, cell315,
    cell316, cell317, cell318, cell319, cell320]⟩

private theorem slab17_ok : slab17.ok = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab17, List.all_cons, List.all_nil, cell198_ok, cell199_ok, cell202_ok, cell203_ok, cell204_ok, cell205_ok, cell206_ok, cell207_ok,
    cell208_ok, cell209_ok, cell210_ok, cell211_ok, cell212_ok, cell213_ok, cell214_ok, cell215_ok,
    cell216_ok, cell217_ok, cell218_ok, cell219_ok, cell220_ok, cell221_ok, cell222_ok, cell223_ok,
    cell224_ok, cell309_ok, cell310_ok, cell311_ok, cell312_ok, cell313_ok, cell314_ok, cell315_ok,
    cell316_ok, cell317_ok, cell318_ok, cell319_ok, cell320_ok, Bool.true_and]
  · decide +kernel

def slabs : List UpperSlab :=
  [slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7,
    slab8, slab9, slab10, slab11, slab12, slab13, slab14, slab15,
    slab16, slab17]

theorem slabs_ok : ∀ S ∈ slabs, S.ok = true := by
  intro S hS
  simp only [slabs, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slab0_ok
  · exact slab1_ok
  · exact slab2_ok
  · exact slab3_ok
  · exact slab4_ok
  · exact slab5_ok
  · exact slab6_ok
  · exact slab7_ok
  · exact slab8_ok
  · exact slab9_ok
  · exact slab10_ok
  · exact slab11_ok
  · exact slab12_ok
  · exact slab13_ok
  · exact slab14_ok
  · exact slab15_ok
  · exact slab16_ok
  · exact slab17_ok

theorem cover_ok : MovingCells.cutoffCover (NQ.ofFrac 7 23)
    (slabs.map fun S => (S.lo, S.hi)) (NQ.ofFrac 133 440) = true := by decide +kernel

end Erdos361.Certificates.Row26Left.RectangleUpper
