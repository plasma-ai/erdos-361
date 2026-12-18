module

public import Erdos361.Certificates.Row26Right.RectangleUpper

/-! # Right Apéry rectangle witnesses (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Right.RectangleUpper

open Row26Left.RectangleUpper

def cell0 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell0_ok : rightWitnessOK cell0 = true := by decide +kernel

def cell1 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell1_ok : rightWitnessOK cell1 = true := by decide +kernel

def cell2 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell2_ok : rightWitnessOK cell2 = true := by decide +kernel

def cell3 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 7681 264000), 0⟩, .shifted⟩

private theorem cell3_ok : rightWitnessOK cell3 = true := by decide +kernel

def cell4 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell4_ok : rightWitnessOK cell4 = true := by decide +kernel

def cell5 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell5_ok : rightWitnessOK cell5 = true := by decide +kernel

def cell6 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell6_ok : rightWitnessOK cell6 = true := by decide +kernel

def cell7 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 504797 31574400)), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 1528691 94723200)), (.ofNQ (NQ.ofFrac 7143 457600))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell7_ok : rightWitnessOK cell7 = true := by decide +kernel

def cell8 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell8_ok : rightWitnessOK cell8 = true := by decide +kernel

def cell9 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.donor 6 (NQ.ofFrac 35280493 3315312000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 35280493 3315312000)), (.ofNQ (NQ.ofFrac 35280493 3315312000)), (.ofNQ (NQ.ofFrac 35280493 3315312000)), (.ofNQ (NQ.ofFrac 35280493 3315312000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩)])⟩

private theorem cell9_ok : rightWitnessOK cell9 = true := by decide +kernel

def cell10 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩),
    (.donor 6 (NQ.ofFrac 16319483 1657656000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16319483 1657656000)), (.ofNQ (NQ.ofFrac 16319483 1657656000)), (.ofNQ (NQ.ofFrac 16319483 1657656000)), (.ofNQ (NQ.ofFrac 16319483 1657656000))⟩)])⟩

private theorem cell10_ok : rightWitnessOK cell10 = true := by decide +kernel

def cell11 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell11_ok : rightWitnessOK cell11 = true := by decide +kernel

def cell12 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell12_ok : rightWitnessOK cell12 = true := by decide +kernel

def cell13 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩)])⟩

private theorem cell13_ok : rightWitnessOK cell13 = true := by decide +kernel

def cell14 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell14_ok : rightWitnessOK cell14 = true := by decide +kernel

def cell15 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 481447 13728000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩)])⟩

private theorem cell15_ok : rightWitnessOK cell15 = true := by decide +kernel

def cell16 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 481447 13728000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 1143739 91520000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 96096000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 481447 96096000)), (.ofNQ (NQ.ofFrac 16109 3203200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩)])⟩

private theorem cell16_ok : rightWitnessOK cell16 = true := by decide +kernel

def cell17 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell17_ok : rightWitnessOK cell17 = true := by decide +kernel

def cell18 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 13312643 1894464000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13312643 1894464000)), (.ofNQ (NQ.ofFrac 13312643 1894464000)), (.ofNQ (NQ.ofFrac 13312643 1894464000)), (.ofNQ (NQ.ofFrac 13312643 1894464000))⟩)])⟩

private theorem cell18_ok : rightWitnessOK cell18 = true := by decide +kernel

def cell19 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell19_ok : rightWitnessOK cell19 = true := by decide +kernel

def cell20 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell20_ok : rightWitnessOK cell20 = true := by decide +kernel

def cell21 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell21_ok : rightWitnessOK cell21 = true := by decide +kernel

def cell22 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 7681 264000), 0⟩, .shifted⟩

private theorem cell22_ok : rightWitnessOK cell22 = true := by decide +kernel

def cell23 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell23_ok : rightWitnessOK cell23 = true := by decide +kernel

def cell24 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell24_ok : rightWitnessOK cell24 = true := by decide +kernel

def cell25 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell25_ok : rightWitnessOK cell25 = true := by decide +kernel

def cell26 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1528691 94723200)), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 1542991 94723200)), (.ofNQ (NQ.ofFrac 592039 37889280))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell26_ok : rightWitnessOK cell26 = true := by decide +kernel

def cell27 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 592039 37889280)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell27_ok : rightWitnessOK cell27 = true := by decide +kernel

def cell28 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.donor 6 (NQ.ofFrac 17702809 1657656000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17702809 1657656000)), (.ofNQ (NQ.ofFrac 17702809 1657656000)), (.ofNQ (NQ.ofFrac 17702809 1657656000)), (.ofNQ (NQ.ofFrac 17702809 1657656000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩)])⟩

private theorem cell28_ok : rightWitnessOK cell28 = true := by decide +kernel

def cell29 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩),
    (.donor 6 (NQ.ofFrac 32764091 3315312000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32764091 3315312000)), (.ofNQ (NQ.ofFrac 32764091 3315312000)), (.ofNQ (NQ.ofFrac 32764091 3315312000)), (.ofNQ (NQ.ofFrac 32764091 3315312000))⟩)])⟩

private theorem cell29_ok : rightWitnessOK cell29 = true := by decide +kernel

def cell30 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell30_ok : rightWitnessOK cell30 = true := by decide +kernel

def cell31 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell31_ok : rightWitnessOK cell31 = true := by decide +kernel

def cell32 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩)])⟩

private theorem cell32_ok : rightWitnessOK cell32 = true := by decide +kernel

def cell33 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell33_ok : rightWitnessOK cell33 = true := by decide +kernel

def cell34 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 481447 13728000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩)])⟩

private theorem cell34_ok : rightWitnessOK cell34 = true := by decide +kernel

def cell35 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 481447 13728000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 1143739 91520000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 96096000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 481447 96096000)), (.ofNQ (NQ.ofFrac 16109 3203200))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩)])⟩

private theorem cell35_ok : rightWitnessOK cell35 = true := by decide +kernel

def cell36 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell36_ok : rightWitnessOK cell36 = true := by decide +kernel

def cell37 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 13348393 1894464000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13348393 1894464000)), (.ofNQ (NQ.ofFrac 13348393 1894464000)), (.ofNQ (NQ.ofFrac 13348393 1894464000)), (.ofNQ (NQ.ofFrac 13348393 1894464000))⟩)])⟩

private theorem cell37_ok : rightWitnessOK cell37 = true := by decide +kernel

def cell38 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell38_ok : rightWitnessOK cell38 = true := by decide +kernel

def cell39 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell39_ok : rightWitnessOK cell39 = true := by decide +kernel

def cell40 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell40_ok : rightWitnessOK cell40 = true := by decide +kernel

def cell41 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 4037 13248), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 0⟩, .shifted⟩

private theorem cell41_ok : rightWitnessOK cell41 = true := by decide +kernel

def cell42 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4037 13248), (NQ.ofFrac 673 2208), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 158671 5491200), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 56962889 5491200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 56962889 5491200000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 11265641 1098240000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 11265641 1098240000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 158671 10982400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 158671 10982400))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 158671 34320000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 158671 34320000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 56962889 5491200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 56962889 5491200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 56962889 5491200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 56962889 5491200000))⟩)])⟩

private theorem cell42_ok : rightWitnessOK cell42 = true := by decide +kernel

def cell43 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4037 13248), (NQ.ofFrac 673 2208), (NQ.ofFrac 158671 5491200), (NQ.ofFrac 397589 13728000), 0⟩, .shifted⟩

private theorem cell43_ok : rightWitnessOK cell43 = true := by decide +kernel

def cell44 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 397589 13728000), (NQ.ofFrac 7681 264000), 0⟩, .shifted⟩

private theorem cell44_ok : rightWitnessOK cell44 = true := by decide +kernel

def cell45 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell45_ok : rightWitnessOK cell45 = true := by decide +kernel

def cell46 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell46_ok : rightWitnessOK cell46 = true := by decide +kernel

def cell47 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell47_ok : rightWitnessOK cell47 = true := by decide +kernel

def cell48 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1542991 94723200)), (.ofNQ (NQ.ofFrac 592039 37889280)), (.ofNQ (NQ.ofFrac 519097 31574400)), (.ofNQ (NQ.ofFrac 199253 12629760))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell48_ok : rightWitnessOK cell48 = true := by decide +kernel

def cell49 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 592039 37889280)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 199253 12629760)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell49_ok : rightWitnessOK cell49 = true := by decide +kernel

def cell50 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩),
    (.donor 6 (NQ.ofFrac 11843581 1105104000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11843581 1105104000)), (.ofNQ (NQ.ofFrac 11843581 1105104000)), (.ofNQ (NQ.ofFrac 11843581 1105104000)), (.ofNQ (NQ.ofFrac 11843581 1105104000))⟩)])⟩

private theorem cell50_ok : rightWitnessOK cell50 = true := by decide +kernel

def cell51 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.donor 6 (NQ.ofFrac 85649 8633625) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85649 8633625)), (.ofNQ (NQ.ofFrac 85649 8633625)), (.ofNQ (NQ.ofFrac 85649 8633625)), (.ofNQ (NQ.ofFrac 85649 8633625))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩)])⟩

private theorem cell51_ok : rightWitnessOK cell51 = true := by decide +kernel

def cell52 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell52_ok : rightWitnessOK cell52 = true := by decide +kernel

def cell53 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell53_ok : rightWitnessOK cell53 = true := by decide +kernel

def cell54 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩)])⟩

private theorem cell54_ok : rightWitnessOK cell54 = true := by decide +kernel

def cell55 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell55_ok : rightWitnessOK cell55 = true := by decide +kernel

def cell56 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 481447 13728000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩)])⟩

private theorem cell56_ok : rightWitnessOK cell56 = true := by decide +kernel

def cell57 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 481447 13728000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.donor 6 (NQ.ofFrac 6242011 841984000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6242011 841984000)), (.ofNQ (NQ.ofFrac 6242011 841984000)), (.ofNQ (NQ.ofFrac 6242011 841984000)), (.ofNQ (NQ.ofFrac 6242011 841984000))⟩)])⟩

private theorem cell57_ok : rightWitnessOK cell57 = true := by decide +kernel

def cell58 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell58_ok : rightWitnessOK cell58 = true := by decide +kernel

def cell59 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.donor 6 (NQ.ofFrac 1487127 210496000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1487127 210496000)), (.ofNQ (NQ.ofFrac 1487127 210496000)), (.ofNQ (NQ.ofFrac 1487127 210496000)), (.ofNQ (NQ.ofFrac 1487127 210496000))⟩)])⟩

private theorem cell59_ok : rightWitnessOK cell59 = true := by decide +kernel

def cell60 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell60_ok : rightWitnessOK cell60 = true := by decide +kernel

def cell61 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell61_ok : rightWitnessOK cell61 = true := by decide +kernel

def cell62 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell62_ok : rightWitnessOK cell62 = true := by decide +kernel

def cell63 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 4039 13248), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 10⟩, (.dual [
    (.base (.pair 2 2 2), ⟨[2, 2], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.base (.pair 2 1 3), ⟨[1, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000))⟩),
    (.donor 7 (NQ.ofFrac 17581417 1894464000) 34, ⟨[7, 8, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 17581417 1894464000)), (.ofNQ (NQ.ofFrac 17581417 1894464000)), (.ofNQ (NQ.ofFrac 17581417 1894464000)), (.ofNQ (NQ.ofFrac 17581417 1894464000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩)])⟩

private theorem cell63_ok : rightWitnessOK cell63 = true := by decide +kernel

def cell64 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 4039 13248), (NQ.ofFrac 505 1656), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 10⟩, (.dual [
    (.base (.pair 2 2 2), ⟨[2, 2], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.base (.pair 2 1 3), ⟨[1, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000))⟩),
    (.donor 7 (NQ.ofFrac 4399823 473616000) 34, ⟨[7, 8, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4399823 473616000)), (.ofNQ (NQ.ofFrac 4399823 473616000)), (.ofNQ (NQ.ofFrac 4399823 473616000)), (.ofNQ (NQ.ofFrac 4399823 473616000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩)])⟩

private theorem cell64_ok : rightWitnessOK cell64 = true := by decide +kernel

def cell65 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 397589 13728000), (NQ.ofFrac 7681 264000), 0⟩, .shifted⟩

private theorem cell65_ok : rightWitnessOK cell65 = true := by decide +kernel

def cell66 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell66_ok : rightWitnessOK cell66 = true := by decide +kernel

def cell67 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell67_ok : rightWitnessOK cell67 = true := by decide +kernel

def cell68 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell68_ok : rightWitnessOK cell68 = true := by decide +kernel

def cell69 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 519097 31574400)), (.ofNQ (NQ.ofFrac 199253 12629760)), (.ofNQ (NQ.ofFrac 1571591 94723200)), (.ofNQ (NQ.ofFrac 603479 37889280))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell69_ok : rightWitnessOK cell69 = true := by decide +kernel

def cell70 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 199253 12629760)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 603479 37889280)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell70_ok : rightWitnessOK cell70 = true := by decide +kernel

def cell71 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩),
    (.donor 6 (NQ.ofFrac 8913967 828828000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8913967 828828000)), (.ofNQ (NQ.ofFrac 8913967 828828000)), (.ofNQ (NQ.ofFrac 8913967 828828000)), (.ofNQ (NQ.ofFrac 8913967 828828000))⟩)])⟩

private theorem cell71_ok : rightWitnessOK cell71 = true := by decide +kernel

def cell72 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.donor 6 (NQ.ofFrac 33014341 3315312000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 33014341 3315312000)), (.ofNQ (NQ.ofFrac 33014341 3315312000)), (.ofNQ (NQ.ofFrac 33014341 3315312000)), (.ofNQ (NQ.ofFrac 33014341 3315312000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩)])⟩

private theorem cell72_ok : rightWitnessOK cell72 = true := by decide +kernel

def cell73 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell73_ok : rightWitnessOK cell73 = true := by decide +kernel

def cell74 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell74_ok : rightWitnessOK cell74 = true := by decide +kernel

def cell75 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 877 11840400)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell75_ok : rightWitnessOK cell75 = true := by decide +kernel

def cell76 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell76_ok : rightWitnessOK cell76 = true := by decide +kernel

def cell77 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 481447 13728000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩)])⟩

private theorem cell77_ok : rightWitnessOK cell77 = true := by decide +kernel

def cell78 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 481447 13728000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.donor 6 (NQ.ofFrac 56321099 7577856000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 56321099 7577856000)), (.ofNQ (NQ.ofFrac 56321099 7577856000)), (.ofNQ (NQ.ofFrac 56321099 7577856000)), (.ofNQ (NQ.ofFrac 56321099 7577856000))⟩)])⟩

private theorem cell78_ok : rightWitnessOK cell78 = true := by decide +kernel

def cell79 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell79_ok : rightWitnessOK cell79 = true := by decide +kernel

def cell80 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩)])⟩

private theorem cell80_ok : rightWitnessOK cell80 = true := by decide +kernel

def cell81 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1253 125000)), (.ofNQ (NQ.ofFrac 5740351 572000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell81_ok : rightWitnessOK cell81 = true := by decide +kernel

def cell82 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell82_ok : rightWitnessOK cell82 = true := by decide +kernel

def cell83 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell83_ok : rightWitnessOK cell83 = true := by decide +kernel

def cell84 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 10⟩, (.dual [
    (.base (.pair 2 2 2), ⟨[2, 2], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.base (.pair 2 1 3), ⟨[1, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000))⟩),
    (.donor 7 (NQ.ofFrac 8817521 947232000) 34, ⟨[7, 8, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8817521 947232000)), (.ofNQ (NQ.ofFrac 8817521 947232000)), (.ofNQ (NQ.ofFrac 8817521 947232000)), (.ofNQ (NQ.ofFrac 8817521 947232000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩)])⟩

private theorem cell84_ok : rightWitnessOK cell84 = true := by decide +kernel

def cell85 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 397589 13728000), (NQ.ofFrac 7681 264000), 0⟩, .shifted⟩

private theorem cell85_ok : rightWitnessOK cell85 = true := by decide +kernel

def cell86 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell86_ok : rightWitnessOK cell86 = true := by decide +kernel

def cell87 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell87_ok : rightWitnessOK cell87 = true := by decide +kernel

def cell88 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell88_ok : rightWitnessOK cell88 = true := by decide +kernel

def cell89 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1571591 94723200)), (.ofNQ (NQ.ofFrac 603479 37889280)), (.ofNQ (NQ.ofFrac 1585891 94723200)), (.ofNQ (NQ.ofFrac 609199 37889280))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell89_ok : rightWitnessOK cell89 = true := by decide +kernel

def cell90 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 603479 37889280)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 609199 37889280)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell90_ok : rightWitnessOK cell90 = true := by decide +kernel

def cell91 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩),
    (.donor 6 (NQ.ofFrac 35780993 3315312000) 31, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 35780993 3315312000)), (.ofNQ (NQ.ofFrac 35780993 3315312000)), (.ofNQ (NQ.ofFrac 35780993 3315312000)), (.ofNQ (NQ.ofFrac 35780993 3315312000))⟩)])⟩

private theorem cell91_ok : rightWitnessOK cell91 = true := by decide +kernel

def cell92 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.donor 6 (NQ.ofFrac 16569733 1657656000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16569733 1657656000)), (.ofNQ (NQ.ofFrac 16569733 1657656000)), (.ofNQ (NQ.ofFrac 16569733 1657656000)), (.ofNQ (NQ.ofFrac 16569733 1657656000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩)])⟩

private theorem cell92_ok : rightWitnessOK cell92 = true := by decide +kernel

def cell93 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell93_ok : rightWitnessOK cell93 = true := by decide +kernel

def cell94 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell94_ok : rightWitnessOK cell94 = true := by decide +kernel

def cell95 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 877 11840400)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 5329 23680800)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell95_ok : rightWitnessOK cell95 = true := by decide +kernel

def cell96 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell96_ok : rightWitnessOK cell96 = true := by decide +kernel

def cell97 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 481447 13728000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 481447 27456000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 34182737 2745600000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 172839473 13728000000))⟩)])⟩

private theorem cell97_ok : rightWitnessOK cell97 = true := by decide +kernel

def cell98 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 481447 13728000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 481447 27456000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 172839473 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.donor 6 (NQ.ofFrac 56464099 7577856000) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 56464099 7577856000)), (.ofNQ (NQ.ofFrac 56464099 7577856000)), (.ofNQ (NQ.ofFrac 56464099 7577856000)), (.ofNQ (NQ.ofFrac 56464099 7577856000))⟩)])⟩

private theorem cell98_ok : rightWitnessOK cell98 = true := by decide +kernel

def cell99 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell99_ok : rightWitnessOK cell99 = true := by decide +kernel

def cell100 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩)])⟩

private theorem cell100_ok : rightWitnessOK cell100 = true := by decide +kernel

def cell101 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 0, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell101_ok : rightWitnessOK cell101 = true := by decide +kernel

def cell102 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell102_ok : rightWitnessOK cell102 = true := by decide +kernel

def cell103 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell103_ok : rightWitnessOK cell103 = true := by decide +kernel

def cell104 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 28228819 2745600000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 28228819 2745600000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩)])⟩

private theorem cell104_ok : rightWitnessOK cell104 = true := by decide +kernel

def cell105 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 397589 13728000), (NQ.ofFrac 7681 264000), 0⟩, .shifted⟩

private theorem cell105_ok : rightWitnessOK cell105 = true := by decide +kernel

def cell106 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell106_ok : rightWitnessOK cell106 = true := by decide +kernel

def cell107 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell107_ok : rightWitnessOK cell107 = true := by decide +kernel

def cell108 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell108_ok : rightWitnessOK cell108 = true := by decide +kernel

def cell109 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1585891 94723200)), (.ofNQ (NQ.ofFrac 609199 37889280)), (.ofNQ (NQ.ofFrac 177799 10524800)), (.ofNQ (NQ.ofFrac 204973 12629760))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 7523 1716000)), (.ofNQ (NQ.ofFrac 7143 1601600))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell109_ok : rightWitnessOK cell109 = true := by decide +kernel

def cell110 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 609199 37889280)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 204973 12629760)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell110_ok : rightWitnessOK cell110 = true := by decide +kernel

def cell111 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 967091 85800000)), (.ofNQ (NQ.ofFrac 7866161 686400000)), (.ofNQ (NQ.ofFrac 967091 85800000)), (.ofNQ (NQ.ofFrac 7866161 686400000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 110791 24024000)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 110791 24024000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩)])⟩

private theorem cell111_ok : rightWitnessOK cell111 = true := by decide +kernel

def cell112 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.donor 6 (NQ.ofFrac 11088197 1105104000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11088197 1105104000)), (.ofNQ (NQ.ofFrac 11088197 1105104000)), (.ofNQ (NQ.ofFrac 11088197 1105104000)), (.ofNQ (NQ.ofFrac 11088197 1105104000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩)])⟩

private theorem cell112_ok : rightWitnessOK cell112 = true := by decide +kernel

def cell113 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell113_ok : rightWitnessOK cell113 = true := by decide +kernel

def cell114 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell114_ok : rightWitnessOK cell114 = true := by decide +kernel

def cell115 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5329 23680800)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 371 986700)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell115_ok : rightWitnessOK cell115 = true := by decide +kernel

def cell116 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell116_ok : rightWitnessOK cell116 = true := by decide +kernel

def cell117 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 1143739 91520000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩)])⟩

private theorem cell117_ok : rightWitnessOK cell117 = true := by decide +kernel

def cell118 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell118_ok : rightWitnessOK cell118 = true := by decide +kernel

def cell119 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩)])⟩

private theorem cell119_ok : rightWitnessOK cell119 = true := by decide +kernel

def cell120 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 0, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell120_ok : rightWitnessOK cell120 = true := by decide +kernel

def cell121 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 1, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000)), (.ofNQ (NQ.ofFrac 5740351 572000000)), (.ofNQ (NQ.ofFrac 1754737 171600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell121_ok : rightWitnessOK cell121 = true := by decide +kernel

def cell122 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell122_ok : rightWitnessOK cell122 = true := by decide +kernel

def cell123 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 28228819 2745600000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 28228819 2745600000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩)])⟩

private theorem cell123_ok : rightWitnessOK cell123 = true := by decide +kernel

def cell124 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 397589 13728000), (NQ.ofFrac 7681 264000), 10⟩, (.dual [
    (.base (.pair 2 2 2), ⟨[2, 2], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000))⟩),
    (.base (.pair 2 1 3), ⟨[1, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 7681 1650000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 7681 1650000))⟩),
    (.donor 7 (NQ.ofFrac 2181871 236808000) 34, ⟨[7, 8, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2181871 236808000)), (.ofNQ (NQ.ofFrac 2181871 236808000)), (.ofNQ (NQ.ofFrac 2181871 236808000)), (.ofNQ (NQ.ofFrac 2181871 236808000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 2757479 264000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 2757479 264000000))⟩)])⟩

private theorem cell124_ok : rightWitnessOK cell124 = true := by decide +kernel

def cell125 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell125_ok : rightWitnessOK cell125 = true := by decide +kernel

def cell126 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell126_ok : rightWitnessOK cell126 = true := by decide +kernel

def cell127 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell127_ok : rightWitnessOK cell127 = true := by decide +kernel

def cell128 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 52661 3432000)), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 52661 3432000)), (.ofNQ (NQ.ofFrac 7143 457600))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 6 0, ⟨[3, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell128_ok : rightWitnessOK cell128 = true := by decide +kernel

def cell129 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 204973 12629760)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 620639 37889280)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell129_ok : rightWitnessOK cell129 = true := by decide +kernel

def cell130 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 967091 85800000)), (.ofNQ (NQ.ofFrac 7866161 686400000)), (.ofNQ (NQ.ofFrac 967091 85800000)), (.ofNQ (NQ.ofFrac 7866161 686400000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 110791 24024000)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 110791 24024000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩)])⟩

private theorem cell130_ok : rightWitnessOK cell130 = true := by decide +kernel

def cell131 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.donor 6 (NQ.ofFrac 8347429 828828000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8347429 828828000)), (.ofNQ (NQ.ofFrac 8347429 828828000)), (.ofNQ (NQ.ofFrac 8347429 828828000)), (.ofNQ (NQ.ofFrac 8347429 828828000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩)])⟩

private theorem cell131_ok : rightWitnessOK cell131 = true := by decide +kernel

def cell132 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell132_ok : rightWitnessOK cell132 = true := by decide +kernel

def cell133 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell133_ok : rightWitnessOK cell133 = true := by decide +kernel

def cell134 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 371 986700)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 12479 23680800)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell134_ok : rightWitnessOK cell134 = true := by decide +kernel

def cell135 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell135_ok : rightWitnessOK cell135 = true := by decide +kernel

def cell136 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 1143739 91520000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩)])⟩

private theorem cell136_ok : rightWitnessOK cell136 = true := by decide +kernel

def cell137 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 16109 457600), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 16109 3203200)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell137_ok : rightWitnessOK cell137 = true := by decide +kernel

def cell138 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩)])⟩

private theorem cell138_ok : rightWitnessOK cell138 = true := by decide +kernel

def cell139 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 7 250), (NQ.ofFrac 32069 1144000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 7 500)), (.ofNQ (NQ.ofFrac 32069 2288000))⟩),
    (.tripled 1 9 0, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 14 3125)), (.ofNQ (NQ.ofFrac 32069 7150000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 2513 250000)), (.ofNQ (NQ.ofFrac 11512771 1144000000))⟩)])⟩

private theorem cell139_ok : rightWitnessOK cell139 = true := by decide +kernel

def cell140 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 32069 1144000), (NQ.ofFrac 9803 343200), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 32069 2288000)), (.ofNQ (NQ.ofFrac 9803 686400))⟩),
    (.tripled 1 9 0, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 32069 7150000)), (.ofNQ (NQ.ofFrac 9803 2145000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 11512771 1144000000)), (.ofNQ (NQ.ofFrac 3519277 343200000))⟩)])⟩

private theorem cell140_ok : rightWitnessOK cell140 = true := by decide +kernel

def cell141 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 9803 343200), (NQ.ofFrac 65961 2288000), 10⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 9803 686400)), (.ofNQ (NQ.ofFrac 65961 4576000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 696013 68640000)), (.ofNQ (NQ.ofFrac 4683231 457600000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 9803 2145000)), (.ofNQ (NQ.ofFrac 65961 14300000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 3519277 343200000)), (.ofNQ (NQ.ofFrac 23679999 2288000000))⟩)])⟩

private theorem cell141_ok : rightWitnessOK cell141 = true := by decide +kernel

def cell142 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 65961 2288000), (NQ.ofFrac 397589 13728000), 10⟩, (.dual [
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩),
    (.tripled 1 9 3, ⟨[1, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 28228819 2745600000)), (.ofNQ (NQ.ofFrac 4683231 457600000)), (.ofNQ (NQ.ofFrac 28228819 2745600000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 65961 4576000)), (.ofNQ (NQ.ofFrac 397589 27456000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 65961 14300000)), (.ofNQ (NQ.ofFrac 397589 85800000))⟩),
    (.tripled 3 7 0, ⟨[3, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩),
    (.tripled 2 8 0, ⟨[2, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 23679999 2288000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000))⟩)])⟩

private theorem cell142_ok : rightWitnessOK cell142 = true := by decide +kernel

def cell143 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 397589 13728000), (NQ.ofFrac 7681 264000), 10⟩, (.dual [
    (.base (.pair 2 2 2), ⟨[2, 2], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000))⟩),
    (.base (.pair 2 1 3), ⟨[1, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000))⟩),
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000)), (.ofNQ (NQ.ofFrac 397589 27456000)), (.ofNQ (NQ.ofFrac 7681 528000))⟩),
    (.seven 6, ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 7681 1650000)), (.ofNQ (NQ.ofFrac 397589 85800000)), (.ofNQ (NQ.ofFrac 7681 1650000))⟩),
    (.donor 7 (NQ.ofFrac 380233 41184000) 34, ⟨[7, 8, 9], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 380233 41184000)), (.ofNQ (NQ.ofFrac 380233 41184000)), (.ofNQ (NQ.ofFrac 380233 41184000)), (.ofNQ (NQ.ofFrac 380233 41184000))⟩),
    (.tripled 5 5 0, ⟨[5, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 2757479 264000000)), (.ofNQ (NQ.ofFrac 142734451 13728000000)), (.ofNQ (NQ.ofFrac 2757479 264000000))⟩)])⟩

private theorem cell143_ok : rightWitnessOK cell143 = true := by decide +kernel

def cell144 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 7681 264000), (NQ.ofFrac 8473 286000), 0⟩, .shifted⟩

private theorem cell144_ok : rightWitnessOK cell144 = true := by decide +kernel

def cell145 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 8473 286000), (NQ.ofFrac 9409 312000), 0⟩, .shifted⟩

private theorem cell145_ok : rightWitnessOK cell145 = true := by decide +kernel

def cell146 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 9409 312000), (NQ.ofFrac 52661 1716000), 0⟩, .shifted⟩

private theorem cell146_ok : rightWitnessOK cell146 = true := by decide +kernel

def cell147 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 52661 1716000), (NQ.ofFrac 7143 228800), 9⟩, (.dual [
    (.base (.pair 2 0 4), ⟨[0, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 52661 3432000)), (.ofNQ (NQ.ofFrac 7143 457600)), (.ofNQ (NQ.ofFrac 52661 3432000)), (.ofNQ (NQ.ofFrac 7143 457600))⟩),
    (.tripled 1 8 0, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 6 0, ⟨[3, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 18905299 1716000000)), (.ofNQ (NQ.ofFrac 2564337 228800000))⟩)])⟩

private theorem cell147_ok : rightWitnessOK cell147 = true := by decide +kernel

def cell148 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 7143 228800), (NQ.ofFrac 13621 429000), 9⟩, (.dual [
    (.tripled 1 8 2, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000)), (.ofNQ (NQ.ofFrac 635727 57200000)), (.ofNQ (NQ.ofFrac 1212269 107250000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 620639 37889280)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 27233 1647360)), (.ofNQ (NQ.ofFrac 13621 858000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 7143 1601600)), (.ofNQ (NQ.ofFrac 13621 3003000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 2564337 228800000)), (.ofNQ (NQ.ofFrac 4889939 429000000))⟩)])⟩

private theorem cell148_ok : rightWitnessOK cell148 = true := by decide +kernel

def cell149 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 13621 429000), (NQ.ofFrac 110791 3432000), 9⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 13621 858000)), (.ofNQ (NQ.ofFrac 110791 6864000))⟩),
    (.tripled 1 8 3, ⟨[1, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 967091 85800000)), (.ofNQ (NQ.ofFrac 7866161 686400000)), (.ofNQ (NQ.ofFrac 967091 85800000)), (.ofNQ (NQ.ofFrac 7866161 686400000))⟩),
    (.base (.eight 6), ⟨[6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 110791 24024000)), (.ofNQ (NQ.ofFrac 13621 3003000)), (.ofNQ (NQ.ofFrac 110791 24024000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩),
    (.tripled 2 7 0, ⟨[2, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 4889939 429000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000))⟩)])⟩

private theorem cell149_ok : rightWitnessOK cell149 = true := by decide +kernel

def cell150 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 110791 3432000), (NQ.ofFrac 18769 572000), 9⟩, (.dual [
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000)), (.ofNQ (NQ.ofFrac 110791 6864000)), (.ofNQ (NQ.ofFrac 18769 1144000))⟩),
    (.donor 6 (NQ.ofFrac 1457167 144144000) 30, ⟨[6, 7, 8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1457167 144144000)), (.ofNQ (NQ.ofFrac 1457167 144144000)), (.ofNQ (NQ.ofFrac 1457167 144144000)), (.ofNQ (NQ.ofFrac 1457167 144144000))⟩),
    (.tripled 4 5 0, ⟨[4, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000)), (.ofNQ (NQ.ofFrac 39773969 3432000000)), (.ofNQ (NQ.ofFrac 6738071 572000000))⟩)])⟩

private theorem cell150_ok : rightWitnessOK cell150 = true := by decide +kernel

def cell151 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 18769 572000), (NQ.ofFrac 114437 3432000), 0⟩, .shifted⟩

private theorem cell151_ok : rightWitnessOK cell151 = true := by decide +kernel

def cell152 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 114437 3432000), (NQ.ofFrac 5813 171600), 0⟩, .shifted⟩

private theorem cell152_ok : rightWitnessOK cell152 = true := by decide +kernel

def cell153 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 5813 171600), (NQ.ofFrac 39361 1144000), 9⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 5813 343200)), (.ofNQ (NQ.ofFrac 39361 2288000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 1 7 0, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 2086867 171600000)), (.ofNQ (NQ.ofFrac 14130599 1144000000))⟩),
    (.base (.physical 8), ⟨[8], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 12479 23680800)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 349 514800)), (.ofNQ (NQ.ofFrac 0 1))⟩)])⟩

private theorem cell153_ok : rightWitnessOK cell153 = true := by decide +kernel

def cell154 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 39361 1144000), (NQ.ofFrac 59953 1716000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 39361 2288000)), (.ofNQ (NQ.ofFrac 59953 3432000))⟩),
    (.tripled 1 7 1, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000)), (.ofNQ (NQ.ofFrac 7045619 572000000)), (.ofNQ (NQ.ofFrac 10731587 858000000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 14130599 1144000000)), (.ofNQ (NQ.ofFrac 21523127 1716000000))⟩)])⟩

private theorem cell154_ok : rightWitnessOK cell154 = true := by decide +kernel

def cell155 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 59953 1716000), (NQ.ofFrac 16109 457600), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 59953 3432000)), (.ofNQ (NQ.ofFrac 16109 915200))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 1143739 91520000)), (.ofNQ (NQ.ofFrac 4256663 343200000)), (.ofNQ (NQ.ofFrac 1143739 91520000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 21523127 1716000000)), (.ofNQ (NQ.ofFrac 5783131 457600000))⟩)])⟩

private theorem cell155_ok : rightWitnessOK cell155 = true := by decide +kernel

def cell156 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 16109 457600), (NQ.ofFrac 485093 13728000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 485093 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 485093 27456000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 485093 27456000)), (.ofNQ (NQ.ofFrac 16109 915200)), (.ofNQ (NQ.ofFrac 485093 27456000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 174148387 13728000000)), (.ofNQ (NQ.ofFrac 5783131 457600000)), (.ofNQ (NQ.ofFrac 174148387 13728000000))⟩),
    (.base (.nested 4), ⟨[5], [4], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.donor 6 (NQ.ofFrac 243533 32947200) 28, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 243533 32947200)), (.ofNQ (NQ.ofFrac 243533 32947200)), (.ofNQ (NQ.ofFrac 243533 32947200)), (.ofNQ (NQ.ofFrac 243533 32947200))⟩)])⟩

private theorem cell156_ok : rightWitnessOK cell156 = true := by decide +kernel

def cell157 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 485093 13728000), (NQ.ofFrac 121729 3432000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 485093 27456000)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 485093 27456000)), (.ofNQ (NQ.ofFrac 121729 6864000))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 34441603 2745600000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 34441603 2745600000)), (.ofNQ (NQ.ofFrac 8642759 686400000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 174148387 13728000000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 174148387 13728000000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 69299 13728000)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 69299 13728000)), (.ofNQ (NQ.ofFrac 121729 24024000))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 174148387 13728000000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 174148387 13728000000)), (.ofNQ (NQ.ofFrac 43700711 3432000000))⟩)])⟩

private theorem cell157_ok : rightWitnessOK cell157 = true := by decide +kernel

def cell158 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 121729 3432000), (NQ.ofFrac 9 250), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 121729 6864000)), (.ofNQ (NQ.ofFrac 9 500))⟩),
    (.tripled 1 7 3, ⟨[1, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000)), (.ofNQ (NQ.ofFrac 8642759 686400000)), (.ofNQ (NQ.ofFrac 639 50000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 121729 24024000)), (.ofNQ (NQ.ofFrac 9 1750))⟩),
    (.tripled 2 6 0, ⟨[2, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 43700711 3432000000)), (.ofNQ (NQ.ofFrac 3231 250000))⟩)])⟩

private theorem cell158_ok : rightWitnessOK cell158 = true := by decide +kernel

def cell159 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 43469 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43469 6624000)), (.ofNQ (NQ.ofFrac 43469 6624000)), (.ofNQ (NQ.ofFrac 43469 6624000)), (.ofNQ (NQ.ofFrac 43469 6624000))⟩)])⟩

private theorem cell159_ok : rightWitnessOK cell159 = true := by decide +kernel

def cell160 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 42503 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42503 6624000)), (.ofNQ (NQ.ofFrac 42503 6624000)), (.ofNQ (NQ.ofFrac 42503 6624000)), (.ofNQ (NQ.ofFrac 42503 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩)])⟩

private theorem cell160_ok : rightWitnessOK cell160 = true := by decide +kernel

def cell161 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 41537 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41537 6624000)), (.ofNQ (NQ.ofFrac 41537 6624000)), (.ofNQ (NQ.ofFrac 41537 6624000)), (.ofNQ (NQ.ofFrac 41537 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell161_ok : rightWitnessOK cell161 = true := by decide +kernel

def cell162 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 40571 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 40571 6624000)), (.ofNQ (NQ.ofFrac 40571 6624000)), (.ofNQ (NQ.ofFrac 40571 6624000)), (.ofNQ (NQ.ofFrac 40571 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell162_ok : rightWitnessOK cell162 = true := by decide +kernel

def cell163 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 7921 1324800) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7921 1324800)), (.ofNQ (NQ.ofFrac 7921 1324800)), (.ofNQ (NQ.ofFrac 7921 1324800)), (.ofNQ (NQ.ofFrac 7921 1324800))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩)])⟩

private theorem cell163_ok : rightWitnessOK cell163 = true := by decide +kernel

def cell164 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 38639 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 38639 6624000)), (.ofNQ (NQ.ofFrac 38639 6624000)), (.ofNQ (NQ.ofFrac 38639 6624000)), (.ofNQ (NQ.ofFrac 38639 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩)])⟩

private theorem cell164_ok : rightWitnessOK cell164 = true := by decide +kernel

def cell165 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩),
    (.donor 6 (NQ.ofFrac 37673 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37673 6624000)), (.ofNQ (NQ.ofFrac 37673 6624000)), (.ofNQ (NQ.ofFrac 37673 6624000)), (.ofNQ (NQ.ofFrac 37673 6624000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩)])⟩

private theorem cell165_ok : rightWitnessOK cell165 = true := by decide +kernel

def cell166 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 0⟩, .shifted⟩

private theorem cell166_ok : rightWitnessOK cell166 = true := by decide +kernel

def cell167 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell167_ok : rightWitnessOK cell167 = true := by decide +kernel

def cell168 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell168_ok : rightWitnessOK cell168 = true := by decide +kernel

def cell169 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell169_ok : rightWitnessOK cell169 = true := by decide +kernel

def cell170 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell170_ok : rightWitnessOK cell170 = true := by decide +kernel

def cell171 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell171_ok : rightWitnessOK cell171 = true := by decide +kernel

def cell172 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell172_ok : rightWitnessOK cell172 = true := by decide +kernel

def cell173 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1200)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 23 1200)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell173_ok : rightWitnessOK cell173 = true := by decide +kernel

def cell174 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell174_ok : rightWitnessOK cell174 = true := by decide +kernel

def cell175 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell175_ok : rightWitnessOK cell175 = true := by decide +kernel

def cell176 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell176_ok : rightWitnessOK cell176 = true := by decide +kernel

def cell177 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell177_ok : rightWitnessOK cell177 = true := by decide +kernel

def cell178 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell178_ok : rightWitnessOK cell178 = true := by decide +kernel

def cell179 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4189 300000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 4189 300000)), (.ofNQ (NQ.ofFrac 5609 400000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell179_ok : rightWitnessOK cell179 = true := by decide +kernel

def cell180 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell180_ok : rightWitnessOK cell180 = true := by decide +kernel

def cell181 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell181_ok : rightWitnessOK cell181 = true := by decide +kernel

def cell182 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell182_ok : rightWitnessOK cell182 = true := by decide +kernel

def cell183 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 21797 3312000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21797 3312000)), (.ofNQ (NQ.ofFrac 21797 3312000)), (.ofNQ (NQ.ofFrac 21797 3312000)), (.ofNQ (NQ.ofFrac 21797 3312000))⟩)])⟩

private theorem cell183_ok : rightWitnessOK cell183 = true := by decide +kernel

def cell184 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 10657 1656000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10657 1656000)), (.ofNQ (NQ.ofFrac 10657 1656000)), (.ofNQ (NQ.ofFrac 10657 1656000)), (.ofNQ (NQ.ofFrac 10657 1656000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩)])⟩

private theorem cell184_ok : rightWitnessOK cell184 = true := by decide +kernel

def cell185 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 20831 3312000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 20831 3312000)), (.ofNQ (NQ.ofFrac 20831 3312000)), (.ofNQ (NQ.ofFrac 20831 3312000)), (.ofNQ (NQ.ofFrac 20831 3312000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell185_ok : rightWitnessOK cell185 = true := by decide +kernel

def cell186 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 5087 828000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5087 828000)), (.ofNQ (NQ.ofFrac 5087 828000)), (.ofNQ (NQ.ofFrac 5087 828000)), (.ofNQ (NQ.ofFrac 5087 828000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell186_ok : rightWitnessOK cell186 = true := by decide +kernel

def cell187 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 3973 662400) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3973 662400)), (.ofNQ (NQ.ofFrac 3973 662400)), (.ofNQ (NQ.ofFrac 3973 662400)), (.ofNQ (NQ.ofFrac 3973 662400))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩)])⟩

private theorem cell187_ok : rightWitnessOK cell187 = true := by decide +kernel

def cell188 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 9691 1656000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9691 1656000)), (.ofNQ (NQ.ofFrac 9691 1656000)), (.ofNQ (NQ.ofFrac 9691 1656000)), (.ofNQ (NQ.ofFrac 9691 1656000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩)])⟩

private theorem cell188_ok : rightWitnessOK cell188 = true := by decide +kernel

def cell189 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩),
    (.donor 6 (NQ.ofFrac 18899 3312000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18899 3312000)), (.ofNQ (NQ.ofFrac 18899 3312000)), (.ofNQ (NQ.ofFrac 18899 3312000)), (.ofNQ (NQ.ofFrac 18899 3312000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩)])⟩

private theorem cell189_ok : rightWitnessOK cell189 = true := by decide +kernel

def cell190 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 0⟩, .shifted⟩

private theorem cell190_ok : rightWitnessOK cell190 = true := by decide +kernel

def cell191 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell191_ok : rightWitnessOK cell191 = true := by decide +kernel

def cell192 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell192_ok : rightWitnessOK cell192 = true := by decide +kernel

def cell193 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell193_ok : rightWitnessOK cell193 = true := by decide +kernel

def cell194 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell194_ok : rightWitnessOK cell194 = true := by decide +kernel

def cell195 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell195_ok : rightWitnessOK cell195 = true := by decide +kernel

def cell196 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell196_ok : rightWitnessOK cell196 = true := by decide +kernel

def cell197 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1200)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 23 1200)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell197_ok : rightWitnessOK cell197 = true := by decide +kernel

def cell198 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell198_ok : rightWitnessOK cell198 = true := by decide +kernel

def cell199 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell199_ok : rightWitnessOK cell199 = true := by decide +kernel

def cell200 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell200_ok : rightWitnessOK cell200 = true := by decide +kernel

def cell201 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell201_ok : rightWitnessOK cell201 = true := by decide +kernel

def cell202 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell202_ok : rightWitnessOK cell202 = true := by decide +kernel

def cell203 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4189 300000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 4189 300000)), (.ofNQ (NQ.ofFrac 5609 400000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell203_ok : rightWitnessOK cell203 = true := by decide +kernel

def cell204 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell204_ok : rightWitnessOK cell204 = true := by decide +kernel

def cell205 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell205_ok : rightWitnessOK cell205 = true := by decide +kernel

def cell206 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell206_ok : rightWitnessOK cell206 = true := by decide +kernel

def cell207 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 14573 2208000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14573 2208000)), (.ofNQ (NQ.ofFrac 14573 2208000)), (.ofNQ (NQ.ofFrac 14573 2208000)), (.ofNQ (NQ.ofFrac 14573 2208000))⟩)])⟩

private theorem cell207_ok : rightWitnessOK cell207 = true := by decide +kernel

def cell208 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 14251 2208000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14251 2208000)), (.ofNQ (NQ.ofFrac 14251 2208000)), (.ofNQ (NQ.ofFrac 14251 2208000)), (.ofNQ (NQ.ofFrac 14251 2208000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩)])⟩

private theorem cell208_ok : rightWitnessOK cell208 = true := by decide +kernel

def cell209 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 4643 736000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4643 736000)), (.ofNQ (NQ.ofFrac 4643 736000)), (.ofNQ (NQ.ofFrac 4643 736000)), (.ofNQ (NQ.ofFrac 4643 736000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell209_ok : rightWitnessOK cell209 = true := by decide +kernel

def cell210 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 13607 2208000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 13607 2208000)), (.ofNQ (NQ.ofFrac 13607 2208000)), (.ofNQ (NQ.ofFrac 13607 2208000)), (.ofNQ (NQ.ofFrac 13607 2208000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell210_ok : rightWitnessOK cell210 = true := by decide +kernel

def cell211 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 2657 441600) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2657 441600)), (.ofNQ (NQ.ofFrac 2657 441600)), (.ofNQ (NQ.ofFrac 2657 441600)), (.ofNQ (NQ.ofFrac 2657 441600))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩)])⟩

private theorem cell211_ok : rightWitnessOK cell211 = true := by decide +kernel

def cell212 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 4321 736000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4321 736000)), (.ofNQ (NQ.ofFrac 4321 736000)), (.ofNQ (NQ.ofFrac 4321 736000)), (.ofNQ (NQ.ofFrac 4321 736000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩)])⟩

private theorem cell212_ok : rightWitnessOK cell212 = true := by decide +kernel

def cell213 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩),
    (.donor 6 (NQ.ofFrac 12641 2208000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 12641 2208000)), (.ofNQ (NQ.ofFrac 12641 2208000)), (.ofNQ (NQ.ofFrac 12641 2208000)), (.ofNQ (NQ.ofFrac 12641 2208000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩)])⟩

private theorem cell213_ok : rightWitnessOK cell213 = true := by decide +kernel

def cell214 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 0⟩, .shifted⟩

private theorem cell214_ok : rightWitnessOK cell214 = true := by decide +kernel

def cell215 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell215_ok : rightWitnessOK cell215 = true := by decide +kernel

def cell216 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell216_ok : rightWitnessOK cell216 = true := by decide +kernel

def cell217 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell217_ok : rightWitnessOK cell217 = true := by decide +kernel

def cell218 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell218_ok : rightWitnessOK cell218 = true := by decide +kernel

def cell219 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell219_ok : rightWitnessOK cell219 = true := by decide +kernel

def cell220 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell220_ok : rightWitnessOK cell220 = true := by decide +kernel

def cell221 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 23 1200)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 23 1200)), (.ofNQ (NQ.ofFrac 77 4000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 8257 600000)), (.ofNQ (NQ.ofFrac 27643 2000000))⟩)])⟩

private theorem cell221_ok : rightWitnessOK cell221 = true := by decide +kernel

def cell222 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell222_ok : rightWitnessOK cell222 = true := by decide +kernel

def cell223 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell223_ok : rightWitnessOK cell223 = true := by decide +kernel

def cell224 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell224_ok : rightWitnessOK cell224 = true := by decide +kernel

def cell225 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell225_ok : rightWitnessOK cell225 = true := by decide +kernel

def cell226 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell226_ok : rightWitnessOK cell226 = true := by decide +kernel

def cell227 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4189 300000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 4189 300000)), (.ofNQ (NQ.ofFrac 5609 400000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell227_ok : rightWitnessOK cell227 = true := by decide +kernel

def cell228 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell228_ok : rightWitnessOK cell228 = true := by decide +kernel

def cell229 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell229_ok : rightWitnessOK cell229 = true := by decide +kernel

def cell230 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 673 2208), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell230_ok : rightWitnessOK cell230 = true := by decide +kernel

def cell231 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 10961 1656000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10961 1656000)), (.ofNQ (NQ.ofFrac 10961 1656000)), (.ofNQ (NQ.ofFrac 10961 1656000)), (.ofNQ (NQ.ofFrac 10961 1656000))⟩)])⟩

private theorem cell231_ok : rightWitnessOK cell231 = true := by decide +kernel

def cell232 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩),
    (.donor 6 (NQ.ofFrac 21439 3312000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21439 3312000)), (.ofNQ (NQ.ofFrac 21439 3312000)), (.ofNQ (NQ.ofFrac 21439 3312000)), (.ofNQ (NQ.ofFrac 21439 3312000))⟩)])⟩

private theorem cell232_ok : rightWitnessOK cell232 = true := by decide +kernel

def cell233 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 5239 828000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5239 828000)), (.ofNQ (NQ.ofFrac 5239 828000)), (.ofNQ (NQ.ofFrac 5239 828000)), (.ofNQ (NQ.ofFrac 5239 828000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell233_ok : rightWitnessOK cell233 = true := by decide +kernel

def cell234 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 20473 3312000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 20473 3312000)), (.ofNQ (NQ.ofFrac 20473 3312000)), (.ofNQ (NQ.ofFrac 20473 3312000)), (.ofNQ (NQ.ofFrac 20473 3312000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell234_ok : rightWitnessOK cell234 = true := by decide +kernel

def cell235 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 1999 331200) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1999 331200)), (.ofNQ (NQ.ofFrac 1999 331200)), (.ofNQ (NQ.ofFrac 1999 331200)), (.ofNQ (NQ.ofFrac 1999 331200))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩)])⟩

private theorem cell235_ok : rightWitnessOK cell235 = true := by decide +kernel

def cell236 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 19507 3312000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 19507 3312000)), (.ofNQ (NQ.ofFrac 19507 3312000)), (.ofNQ (NQ.ofFrac 19507 3312000)), (.ofNQ (NQ.ofFrac 19507 3312000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩)])⟩

private theorem cell236_ok : rightWitnessOK cell236 = true := by decide +kernel

def cell237 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩),
    (.donor 6 (NQ.ofFrac 1189 207000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1189 207000)), (.ofNQ (NQ.ofFrac 1189 207000)), (.ofNQ (NQ.ofFrac 1189 207000)), (.ofNQ (NQ.ofFrac 1189 207000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩)])⟩

private theorem cell237_ok : rightWitnessOK cell237 = true := by decide +kernel

def cell238 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500))⟩),
    (.donor 6 (NQ.ofFrac 18541 3312000) 26, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 18541 3312000)), (.ofNQ (NQ.ofFrac 18541 3312000)), (.ofNQ (NQ.ofFrac 18541 3312000)), (.ofNQ (NQ.ofFrac 18541 3312000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375))⟩)])⟩

private theorem cell238_ok : rightWitnessOK cell238 = true := by decide +kernel

def cell239 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell239_ok : rightWitnessOK cell239 = true := by decide +kernel

def cell240 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell240_ok : rightWitnessOK cell240 = true := by decide +kernel

def cell241 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell241_ok : rightWitnessOK cell241 = true := by decide +kernel

def cell242 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell242_ok : rightWitnessOK cell242 = true := by decide +kernel

def cell243 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell243_ok : rightWitnessOK cell243 = true := by decide +kernel

def cell244 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell244_ok : rightWitnessOK cell244 = true := by decide +kernel

def cell245 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 0⟩, .shifted⟩

private theorem cell245_ok : rightWitnessOK cell245 = true := by decide +kernel

def cell246 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell246_ok : rightWitnessOK cell246 = true := by decide +kernel

def cell247 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell247_ok : rightWitnessOK cell247 = true := by decide +kernel

def cell248 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell248_ok : rightWitnessOK cell248 = true := by decide +kernel

def cell249 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell249_ok : rightWitnessOK cell249 = true := by decide +kernel

def cell250 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell250_ok : rightWitnessOK cell250 = true := by decide +kernel

def cell251 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell251_ok : rightWitnessOK cell251 = true := by decide +kernel

def cell252 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell252_ok : rightWitnessOK cell252 = true := by decide +kernel

def cell253 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell253_ok : rightWitnessOK cell253 = true := by decide +kernel

def cell254 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 505 1656), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell254_ok : rightWitnessOK cell254 = true := by decide +kernel

def cell255 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 43969 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43969 6624000)), (.ofNQ (NQ.ofFrac 43969 6624000)), (.ofNQ (NQ.ofFrac 43969 6624000)), (.ofNQ (NQ.ofFrac 43969 6624000))⟩)])⟩

private theorem cell255_ok : rightWitnessOK cell255 = true := by decide +kernel

def cell256 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩),
    (.donor 6 (NQ.ofFrac 43003 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43003 6624000)), (.ofNQ (NQ.ofFrac 43003 6624000)), (.ofNQ (NQ.ofFrac 43003 6624000)), (.ofNQ (NQ.ofFrac 43003 6624000))⟩)])⟩

private theorem cell256_ok : rightWitnessOK cell256 = true := by decide +kernel

def cell257 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 42037 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42037 6624000)), (.ofNQ (NQ.ofFrac 42037 6624000)), (.ofNQ (NQ.ofFrac 42037 6624000)), (.ofNQ (NQ.ofFrac 42037 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell257_ok : rightWitnessOK cell257 = true := by decide +kernel

def cell258 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 41071 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41071 6624000)), (.ofNQ (NQ.ofFrac 41071 6624000)), (.ofNQ (NQ.ofFrac 41071 6624000)), (.ofNQ (NQ.ofFrac 41071 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell258_ok : rightWitnessOK cell258 = true := by decide +kernel

def cell259 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 8021 1324800) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8021 1324800)), (.ofNQ (NQ.ofFrac 8021 1324800)), (.ofNQ (NQ.ofFrac 8021 1324800)), (.ofNQ (NQ.ofFrac 8021 1324800))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩)])⟩

private theorem cell259_ok : rightWitnessOK cell259 = true := by decide +kernel

def cell260 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 39139 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39139 6624000)), (.ofNQ (NQ.ofFrac 39139 6624000)), (.ofNQ (NQ.ofFrac 39139 6624000)), (.ofNQ (NQ.ofFrac 39139 6624000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩)])⟩

private theorem cell260_ok : rightWitnessOK cell260 = true := by decide +kernel

def cell261 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩),
    (.donor 6 (NQ.ofFrac 38173 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 38173 6624000)), (.ofNQ (NQ.ofFrac 38173 6624000)), (.ofNQ (NQ.ofFrac 38173 6624000)), (.ofNQ (NQ.ofFrac 38173 6624000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩)])⟩

private theorem cell261_ok : rightWitnessOK cell261 = true := by decide +kernel

def cell262 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500))⟩),
    (.donor 6 (NQ.ofFrac 37207 6624000) 26, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37207 6624000)), (.ofNQ (NQ.ofFrac 37207 6624000)), (.ofNQ (NQ.ofFrac 37207 6624000)), (.ofNQ (NQ.ofFrac 37207 6624000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375))⟩)])⟩

private theorem cell262_ok : rightWitnessOK cell262 = true := by decide +kernel

def cell263 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell263_ok : rightWitnessOK cell263 = true := by decide +kernel

def cell264 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell264_ok : rightWitnessOK cell264 = true := by decide +kernel

def cell265 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell265_ok : rightWitnessOK cell265 = true := by decide +kernel

def cell266 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell266_ok : rightWitnessOK cell266 = true := by decide +kernel

def cell267 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell267_ok : rightWitnessOK cell267 = true := by decide +kernel

def cell268 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell268_ok : rightWitnessOK cell268 = true := by decide +kernel

def cell269 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 0⟩, .shifted⟩

private theorem cell269_ok : rightWitnessOK cell269 = true := by decide +kernel

def cell270 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell270_ok : rightWitnessOK cell270 = true := by decide +kernel

def cell271 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell271_ok : rightWitnessOK cell271 = true := by decide +kernel

def cell272 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell272_ok : rightWitnessOK cell272 = true := by decide +kernel

def cell273 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell273_ok : rightWitnessOK cell273 = true := by decide +kernel

def cell274 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 47 7500)), (.ofNQ (NQ.ofFrac 59 9375))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell274_ok : rightWitnessOK cell274 = true := by decide +kernel

def cell275 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell275_ok : rightWitnessOK cell275 = true := by decide +kernel

def cell276 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell276_ok : rightWitnessOK cell276 = true := by decide +kernel

def cell277 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell277_ok : rightWitnessOK cell277 = true := by decide +kernel

def cell278 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell278_ok : rightWitnessOK cell278 = true := by decide +kernel

def cell279 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 7349 1104000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7349 1104000)), (.ofNQ (NQ.ofFrac 7349 1104000)), (.ofNQ (NQ.ofFrac 7349 1104000)), (.ofNQ (NQ.ofFrac 7349 1104000))⟩)])⟩

private theorem cell279_ok : rightWitnessOK cell279 = true := by decide +kernel

def cell280 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩),
    (.donor 6 (NQ.ofFrac 599 92000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 599 92000)), (.ofNQ (NQ.ofFrac 599 92000)), (.ofNQ (NQ.ofFrac 599 92000)), (.ofNQ (NQ.ofFrac 599 92000))⟩)])⟩

private theorem cell280_ok : rightWitnessOK cell280 = true := by decide +kernel

def cell281 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 7027 1104000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7027 1104000)), (.ofNQ (NQ.ofFrac 7027 1104000)), (.ofNQ (NQ.ofFrac 7027 1104000)), (.ofNQ (NQ.ofFrac 7027 1104000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell281_ok : rightWitnessOK cell281 = true := by decide +kernel

def cell282 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 3433 552000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 3433 552000)), (.ofNQ (NQ.ofFrac 3433 552000)), (.ofNQ (NQ.ofFrac 3433 552000)), (.ofNQ (NQ.ofFrac 3433 552000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell282_ok : rightWitnessOK cell282 = true := by decide +kernel

def cell283 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 447 73600) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 447 73600)), (.ofNQ (NQ.ofFrac 447 73600)), (.ofNQ (NQ.ofFrac 447 73600)), (.ofNQ (NQ.ofFrac 447 73600))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩)])⟩

private theorem cell283_ok : rightWitnessOK cell283 = true := by decide +kernel

def cell284 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 409 69000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 409 69000)), (.ofNQ (NQ.ofFrac 409 69000)), (.ofNQ (NQ.ofFrac 409 69000)), (.ofNQ (NQ.ofFrac 409 69000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩)])⟩

private theorem cell284_ok : rightWitnessOK cell284 = true := by decide +kernel

def cell285 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩),
    (.donor 6 (NQ.ofFrac 6383 1104000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6383 1104000)), (.ofNQ (NQ.ofFrac 6383 1104000)), (.ofNQ (NQ.ofFrac 6383 1104000)), (.ofNQ (NQ.ofFrac 6383 1104000))⟩)])⟩

private theorem cell285_ok : rightWitnessOK cell285 = true := by decide +kernel

def cell286 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500))⟩),
    (.donor 6 (NQ.ofFrac 1037 184000) 26, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 1037 184000)), (.ofNQ (NQ.ofFrac 1037 184000)), (.ofNQ (NQ.ofFrac 1037 184000)), (.ofNQ (NQ.ofFrac 1037 184000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375))⟩)])⟩

private theorem cell286_ok : rightWitnessOK cell286 = true := by decide +kernel

def cell287 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell287_ok : rightWitnessOK cell287 = true := by decide +kernel

def cell288 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell288_ok : rightWitnessOK cell288 = true := by decide +kernel

def cell289 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell289_ok : rightWitnessOK cell289 = true := by decide +kernel

def cell290 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell290_ok : rightWitnessOK cell290 = true := by decide +kernel

def cell291 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell291_ok : rightWitnessOK cell291 = true := by decide +kernel

def cell292 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell292_ok : rightWitnessOK cell292 = true := by decide +kernel

def cell293 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 0⟩, .shifted⟩

private theorem cell293_ok : rightWitnessOK cell293 = true := by decide +kernel

def cell294 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell294_ok : rightWitnessOK cell294 = true := by decide +kernel

def cell295 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell295_ok : rightWitnessOK cell295 = true := by decide +kernel

def cell296 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell296_ok : rightWitnessOK cell296 = true := by decide +kernel

def cell297 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell297_ok : rightWitnessOK cell297 = true := by decide +kernel

def cell298 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell298_ok : rightWitnessOK cell298 = true := by decide +kernel

def cell299 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell299_ok : rightWitnessOK cell299 = true := by decide +kernel

def cell300 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell300_ok : rightWitnessOK cell300 = true := by decide +kernel

def cell301 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell301_ok : rightWitnessOK cell301 = true := by decide +kernel

def cell302 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell302_ok : rightWitnessOK cell302 = true := by decide +kernel

def cell303 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 44219 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 44219 6624000)), (.ofNQ (NQ.ofFrac 44219 6624000)), (.ofNQ (NQ.ofFrac 44219 6624000)), (.ofNQ (NQ.ofFrac 44219 6624000))⟩)])⟩

private theorem cell303_ok : rightWitnessOK cell303 = true := by decide +kernel

def cell304 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩),
    (.donor 6 (NQ.ofFrac 43253 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 43253 6624000)), (.ofNQ (NQ.ofFrac 43253 6624000)), (.ofNQ (NQ.ofFrac 43253 6624000)), (.ofNQ (NQ.ofFrac 43253 6624000))⟩)])⟩

private theorem cell304_ok : rightWitnessOK cell304 = true := by decide +kernel

def cell305 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 42287 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42287 6624000)), (.ofNQ (NQ.ofFrac 42287 6624000)), (.ofNQ (NQ.ofFrac 42287 6624000)), (.ofNQ (NQ.ofFrac 42287 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩)])⟩

private theorem cell305_ok : rightWitnessOK cell305 = true := by decide +kernel

def cell306 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 41321 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41321 6624000)), (.ofNQ (NQ.ofFrac 41321 6624000)), (.ofNQ (NQ.ofFrac 41321 6624000)), (.ofNQ (NQ.ofFrac 41321 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell306_ok : rightWitnessOK cell306 = true := by decide +kernel

def cell307 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 8071 1324800) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8071 1324800)), (.ofNQ (NQ.ofFrac 8071 1324800)), (.ofNQ (NQ.ofFrac 8071 1324800)), (.ofNQ (NQ.ofFrac 8071 1324800))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩)])⟩

private theorem cell307_ok : rightWitnessOK cell307 = true := by decide +kernel

def cell308 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 39389 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39389 6624000)), (.ofNQ (NQ.ofFrac 39389 6624000)), (.ofNQ (NQ.ofFrac 39389 6624000)), (.ofNQ (NQ.ofFrac 39389 6624000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩)])⟩

private theorem cell308_ok : rightWitnessOK cell308 = true := by decide +kernel

def cell309 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 38423 6624000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 38423 6624000)), (.ofNQ (NQ.ofFrac 38423 6624000)), (.ofNQ (NQ.ofFrac 38423 6624000)), (.ofNQ (NQ.ofFrac 38423 6624000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩)])⟩

private theorem cell309_ok : rightWitnessOK cell309 = true := by decide +kernel

def cell310 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500))⟩),
    (.donor 6 (NQ.ofFrac 37457 6624000) 26, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37457 6624000)), (.ofNQ (NQ.ofFrac 37457 6624000)), (.ofNQ (NQ.ofFrac 37457 6624000)), (.ofNQ (NQ.ofFrac 37457 6624000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375))⟩)])⟩

private theorem cell310_ok : rightWitnessOK cell310 = true := by decide +kernel

def cell311 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 0⟩, .shifted⟩

private theorem cell311_ok : rightWitnessOK cell311 = true := by decide +kernel

def cell312 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell312_ok : rightWitnessOK cell312 = true := by decide +kernel

def cell313 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell313_ok : rightWitnessOK cell313 = true := by decide +kernel

def cell314 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell314_ok : rightWitnessOK cell314 = true := by decide +kernel

def cell315 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell315_ok : rightWitnessOK cell315 = true := by decide +kernel

def cell316 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell316_ok : rightWitnessOK cell316 = true := by decide +kernel

def cell317 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 0⟩, .shifted⟩

private theorem cell317_ok : rightWitnessOK cell317 = true := by decide +kernel

def cell318 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell318_ok : rightWitnessOK cell318 = true := by decide +kernel

def cell319 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 5191 375000)), (.ofNQ (NQ.ofFrac 41707 3000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell319_ok : rightWitnessOK cell319 = true := by decide +kernel

def cell320 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell320_ok : rightWitnessOK cell320 = true := by decide +kernel

def cell321 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell321_ok : rightWitnessOK cell321 = true := by decide +kernel

def cell322 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 4183 300000)), (.ofNQ (NQ.ofFrac 5251 375000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell322_ok : rightWitnessOK cell322 = true := by decide +kernel

def cell323 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell323_ok : rightWitnessOK cell323 = true := by decide +kernel

def cell324 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell324_ok : rightWitnessOK cell324 = true := by decide +kernel

def cell325 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell325_ok : rightWitnessOK cell325 = true := by decide +kernel

def cell326 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell326_ok : rightWitnessOK cell326 = true := by decide +kernel

def cell327 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 9 250), (NQ.ofFrac 217 6000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 9 500)), (.ofNQ (NQ.ofFrac 217 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 9 1750)), (.ofNQ (NQ.ofFrac 31 6000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 3231 250000)), (.ofNQ (NQ.ofFrac 77903 6000000))⟩),
    (.donor 6 (NQ.ofFrac 241 36000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 241 36000)), (.ofNQ (NQ.ofFrac 241 36000)), (.ofNQ (NQ.ofFrac 241 36000)), (.ofNQ (NQ.ofFrac 241 36000))⟩)])⟩

private theorem cell327_ok : rightWitnessOK cell327 = true := by decide +kernel

def cell328 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 217 6000), (NQ.ofFrac 109 3000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 217 12000)), (.ofNQ (NQ.ofFrac 109 6000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 31 6000)), (.ofNQ (NQ.ofFrac 109 21000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 77903 6000000)), (.ofNQ (NQ.ofFrac 39131 3000000))⟩),
    (.donor 6 (NQ.ofFrac 943 144000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 943 144000)), (.ofNQ (NQ.ofFrac 943 144000)), (.ofNQ (NQ.ofFrac 943 144000)), (.ofNQ (NQ.ofFrac 943 144000))⟩)])⟩

private theorem cell328_ok : rightWitnessOK cell328 = true := by decide +kernel

def cell329 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 109 3000), (NQ.ofFrac 73 2000), 8⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 109 21000)), (.ofNQ (NQ.ofFrac 73 14000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 109 6000)), (.ofNQ (NQ.ofFrac 73 4000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 39131 3000000)), (.ofNQ (NQ.ofFrac 26207 2000000))⟩),
    (.donor 6 (NQ.ofFrac 461 72000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 461 72000)), (.ofNQ (NQ.ofFrac 461 72000)), (.ofNQ (NQ.ofFrac 461 72000)), (.ofNQ (NQ.ofFrac 461 72000))⟩)])⟩

private theorem cell329_ok : rightWitnessOK cell329 = true := by decide +kernel

def cell330 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 73 2000), (NQ.ofFrac 11 300), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 901 144000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 901 144000)), (.ofNQ (NQ.ofFrac 901 144000)), (.ofNQ (NQ.ofFrac 901 144000)), (.ofNQ (NQ.ofFrac 901 144000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 26207 2000000)), (.ofNQ (NQ.ofFrac 3949 300000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 73 4000)), (.ofNQ (NQ.ofFrac 11 600))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 73 14000)), (.ofNQ (NQ.ofFrac 11 2100))⟩)])⟩

private theorem cell330_ok : rightWitnessOK cell330 = true := by decide +kernel

def cell331 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 11 300), (NQ.ofFrac 221 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 11 1800) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 1800)), (.ofNQ (NQ.ofFrac 11 1800)), (.ofNQ (NQ.ofFrac 11 1800)), (.ofNQ (NQ.ofFrac 11 1800))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 11 600)), (.ofNQ (NQ.ofFrac 221 12000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 3949 300000)), (.ofNQ (NQ.ofFrac 79339 6000000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 11 2100)), (.ofNQ (NQ.ofFrac 221 42000))⟩)])⟩

private theorem cell331_ok : rightWitnessOK cell331 = true := by decide +kernel

def cell332 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 221 6000), (NQ.ofFrac 37 1000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 859 144000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 859 144000)), (.ofNQ (NQ.ofFrac 859 144000)), (.ofNQ (NQ.ofFrac 859 144000)), (.ofNQ (NQ.ofFrac 859 144000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 79339 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 221 12000)), (.ofNQ (NQ.ofFrac 37 2000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 221 42000)), (.ofNQ (NQ.ofFrac 37 7000))⟩)])⟩

private theorem cell332_ok : rightWitnessOK cell332 = true := by decide +kernel

def cell333 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 37 1000), (NQ.ofFrac 223 6000), 8⟩, (.dual [
    (.donor 6 (NQ.ofFrac 419 72000) 27, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 419 72000)), (.ofNQ (NQ.ofFrac 419 72000)), (.ofNQ (NQ.ofFrac 419 72000)), (.ofNQ (NQ.ofFrac 419 72000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 37 2000)), (.ofNQ (NQ.ofFrac 223 12000))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 37 7000)), (.ofNQ (NQ.ofFrac 223 42000))⟩),
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 13283 1000000)), (.ofNQ (NQ.ofFrac 80057 6000000))⟩)])⟩

private theorem cell333_ok : rightWitnessOK cell333 = true := by decide +kernel

def cell334 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 223 6000), (NQ.ofFrac 14 375), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 80057 6000000)), (.ofNQ (NQ.ofFrac 2513 187500))⟩),
    (.donor 6 (NQ.ofFrac 817 144000) 26, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 817 144000)), (.ofNQ (NQ.ofFrac 817 144000)), (.ofNQ (NQ.ofFrac 817 144000)), (.ofNQ (NQ.ofFrac 817 144000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 223 12000)), (.ofNQ (NQ.ofFrac 7 375))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 223 42000)), (.ofNQ (NQ.ofFrac 2 375))⟩)])⟩

private theorem cell334_ok : rightWitnessOK cell334 = true := by decide +kernel

def cell335 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 14 375), (NQ.ofFrac 3 80), 8⟩, (.dual [
    (.tripled 4 4 0, ⟨[4, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 1077 80000)), (.ofNQ (NQ.ofFrac 2513 187500)), (.ofNQ (NQ.ofFrac 1077 80000))⟩),
    (.donor 6 (NQ.ofFrac 199 36000) 26, ⟨[6, 7], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 199 36000)), (.ofNQ (NQ.ofFrac 199 36000)), (.ofNQ (NQ.ofFrac 199 36000)), (.ofNQ (NQ.ofFrac 199 36000))⟩),
    (.base (.pair 2 1 2), ⟨[1, 2], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 3 160)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 3 160))⟩),
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 3 160)), (.ofNQ (NQ.ofFrac 7 375)), (.ofNQ (NQ.ofFrac 3 160))⟩),
    (.base (.eight 5), ⟨[5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 3 560)), (.ofNQ (NQ.ofFrac 2 375)), (.ofNQ (NQ.ofFrac 3 560))⟩)])⟩

private theorem cell335_ok : rightWitnessOK cell335 = true := by decide +kernel

def cell336 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 3 80), (NQ.ofFrac 113 3000), 0⟩, .shifted⟩

private theorem cell336_ok : rightWitnessOK cell336 = true := by decide +kernel

def cell337 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 113 3000), (NQ.ofFrac 227 6000), 0⟩, .shifted⟩

private theorem cell337_ok : rightWitnessOK cell337 = true := by decide +kernel

def cell338 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 227 6000), (NQ.ofFrac 19 500), 0⟩, .shifted⟩

private theorem cell338_ok : rightWitnessOK cell338 = true := by decide +kernel

def cell339 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 19 500), (NQ.ofFrac 229 6000), 0⟩, .shifted⟩

private theorem cell339_ok : rightWitnessOK cell339 = true := by decide +kernel

def cell340 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 229 6000), (NQ.ofFrac 23 600), 0⟩, .shifted⟩

private theorem cell340_ok : rightWitnessOK cell340 = true := by decide +kernel

def cell341 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 23 600), (NQ.ofFrac 77 2000), 0⟩, .shifted⟩

private theorem cell341_ok : rightWitnessOK cell341 = true := by decide +kernel

def cell342 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 77 2000), (NQ.ofFrac 29 750), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 77 4000)), (.ofNQ (NQ.ofFrac 29 1500))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 27643 2000000)), (.ofNQ (NQ.ofFrac 10411 750000))⟩)])⟩

private theorem cell342_ok : rightWitnessOK cell342 = true := by decide +kernel

def cell343 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 29 750), (NQ.ofFrac 233 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 29 1500)), (.ofNQ (NQ.ofFrac 233 12000))⟩),
    (.tripled 1 6 0, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 10411 750000)), (.ofNQ (NQ.ofFrac 83647 6000000))⟩)])⟩

private theorem cell343_ok : rightWitnessOK cell343 = true := by decide +kernel

def cell344 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 233 6000), (NQ.ofFrac 39 1000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 233 12000)), (.ofNQ (NQ.ofFrac 39 2000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 41707 3000000)), (.ofNQ (NQ.ofFrac 6981 500000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 83647 6000000)), (.ofNQ (NQ.ofFrac 14001 1000000))⟩)])⟩

private theorem cell344_ok : rightWitnessOK cell344 = true := by decide +kernel

def cell345 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 39 1000), (NQ.ofFrac 47 1200), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 39 2000)), (.ofNQ (NQ.ofFrac 47 2400))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 6981 500000)), (.ofNQ (NQ.ofFrac 8413 600000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 14001 1000000)), (.ofNQ (NQ.ofFrac 16873 1200000))⟩)])⟩

private theorem cell345_ok : rightWitnessOK cell345 = true := by decide +kernel

def cell346 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 47 1200), (NQ.ofFrac 59 1500), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 47 2400)), (.ofNQ (NQ.ofFrac 59 3000))⟩),
    (.tripled 1 6 1, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 10561 750000)), (.ofNQ (NQ.ofFrac 8413 600000)), (.ofNQ (NQ.ofFrac 10561 750000))⟩),
    (.base (.nested 3), ⟨[4], [3], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1)), (.ofNQ (NQ.ofFrac 0 1))⟩),
    (.tripled 3 4 0, ⟨[3, 4], [], (NQ.ofFrac 1 2), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 16873 1200000)), (.ofNQ (NQ.ofFrac 21181 1500000))⟩)])⟩

private theorem cell346_ok : rightWitnessOK cell346 = true := by decide +kernel

def cell347 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 59 1500), (NQ.ofFrac 79 2000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 59 3000)), (.ofNQ (NQ.ofFrac 79 4000))⟩),
    (.tripled 1 6 2, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000)), (.ofNQ (NQ.ofFrac 5251 375000)), (.ofNQ (NQ.ofFrac 7031 500000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 59 9375)), (.ofNQ (NQ.ofFrac 79 12500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 21181 1500000)), (.ofNQ (NQ.ofFrac 28361 2000000))⟩)])⟩

private theorem cell347_ok : rightWitnessOK cell347 = true := by decide +kernel

def cell348 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 79 2000), (NQ.ofFrac 119 3000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 79 4000)), (.ofNQ (NQ.ofFrac 119 6000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 5609 400000)), (.ofNQ (NQ.ofFrac 8449 600000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 79 12500)), (.ofNQ (NQ.ofFrac 119 18750))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 28361 2000000)), (.ofNQ (NQ.ofFrac 42721 3000000))⟩)])⟩

private theorem cell348_ok : rightWitnessOK cell348 = true := by decide +kernel

def cell349 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 119 3000), (NQ.ofFrac 239 6000), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 119 6000)), (.ofNQ (NQ.ofFrac 239 12000))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 8449 600000)), (.ofNQ (NQ.ofFrac 16969 1200000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 119 18750)), (.ofNQ (NQ.ofFrac 239 37500))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 42721 3000000)), (.ofNQ (NQ.ofFrac 85801 6000000))⟩)])⟩

private theorem cell349_ok : rightWitnessOK cell349 = true := by decide +kernel

def cell350 : UpperWitness :=
  ⟨⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36), (NQ.ofFrac 239 6000), (NQ.ofFrac 1 25), 7⟩, (.dual [
    (.base (.pair 2 0 3), ⟨[0, 3], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50)), (.ofNQ (NQ.ofFrac 239 12000)), (.ofNQ (NQ.ofFrac 1 50))⟩),
    (.tripled 1 6 3, ⟨[1, 6], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000)), (.ofNQ (NQ.ofFrac 16969 1200000)), (.ofNQ (NQ.ofFrac 71 5000))⟩),
    (.seven 4, ⟨[4], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625)), (.ofNQ (NQ.ofFrac 239 37500)), (.ofNQ (NQ.ofFrac 4 625))⟩),
    (.tripled 2 5 0, ⟨[2, 5], [], (NQ.ofFrac 1 1), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000)), (.ofNQ (NQ.ofFrac 85801 6000000)), (.ofNQ (NQ.ofFrac 359 25000))⟩)])⟩

private theorem cell350_ok : rightWitnessOK cell350 = true := by decide +kernel

def slab0 : UpperSlab :=
  ⟨(NQ.ofFrac 7 23), (NQ.ofFrac 2017 6624),
    [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7,
    cell8, cell9, cell10, cell11, cell12, cell13, cell14, cell15,
    cell16, cell17, cell18, cell159, cell160, cell161, cell162, cell163,
    cell164, cell165, cell166, cell167, cell168, cell169, cell170, cell171,
    cell172, cell173, cell174, cell175, cell176, cell177, cell178, cell179,
    cell180, cell181, cell182]⟩

private theorem slab0_ok : rightSlabOK slab0 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab0, List.all_cons, List.all_nil, cell0_ok, cell1_ok, cell2_ok, cell3_ok, cell4_ok, cell5_ok, cell6_ok, cell7_ok,
    cell8_ok, cell9_ok, cell10_ok, cell11_ok, cell12_ok, cell13_ok, cell14_ok, cell15_ok,
    cell16_ok, cell17_ok, cell18_ok, cell159_ok, cell160_ok, cell161_ok, cell162_ok, cell163_ok,
    cell164_ok, cell165_ok, cell166_ok, cell167_ok, cell168_ok, cell169_ok, cell170_ok, cell171_ok,
    cell172_ok, cell173_ok, cell174_ok, cell175_ok, cell176_ok, cell177_ok, cell178_ok, cell179_ok,
    cell180_ok, cell181_ok, cell182_ok, Bool.true_and]
  · decide +kernel

def slab1 : UpperSlab :=
  ⟨(NQ.ofFrac 2017 6624), (NQ.ofFrac 1009 3312),
    [cell19, cell20, cell21, cell22, cell23, cell24, cell25, cell26,
    cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34,
    cell35, cell36, cell37, cell183, cell184, cell185, cell186, cell187,
    cell188, cell189, cell190, cell191, cell192, cell193, cell194, cell195,
    cell196, cell197, cell198, cell199, cell200, cell201, cell202, cell203,
    cell204, cell205, cell206]⟩

private theorem slab1_ok : rightSlabOK slab1 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab1, List.all_cons, List.all_nil, cell19_ok, cell20_ok, cell21_ok, cell22_ok, cell23_ok, cell24_ok, cell25_ok, cell26_ok,
    cell27_ok, cell28_ok, cell29_ok, cell30_ok, cell31_ok, cell32_ok, cell33_ok, cell34_ok,
    cell35_ok, cell36_ok, cell37_ok, cell183_ok, cell184_ok, cell185_ok, cell186_ok, cell187_ok,
    cell188_ok, cell189_ok, cell190_ok, cell191_ok, cell192_ok, cell193_ok, cell194_ok, cell195_ok,
    cell196_ok, cell197_ok, cell198_ok, cell199_ok, cell200_ok, cell201_ok, cell202_ok, cell203_ok,
    cell204_ok, cell205_ok, cell206_ok, Bool.true_and]
  · decide +kernel

def slab2 : UpperSlab :=
  ⟨(NQ.ofFrac 1009 3312), (NQ.ofFrac 4037 13248),
    [cell38, cell39, cell40, cell41, cell44, cell45, cell46, cell47,
    cell48, cell49, cell50, cell51, cell52, cell53, cell54, cell55,
    cell56, cell57, cell58, cell59, cell207, cell208, cell209, cell210,
    cell211, cell212, cell213, cell214, cell215, cell216, cell217, cell218,
    cell219, cell220, cell221, cell222, cell223, cell224, cell225, cell226,
    cell227, cell228, cell229, cell230]⟩

private theorem slab2_ok : rightSlabOK slab2 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab2, List.all_cons, List.all_nil, cell38_ok, cell39_ok, cell40_ok, cell41_ok, cell44_ok, cell45_ok, cell46_ok, cell47_ok,
    cell48_ok, cell49_ok, cell50_ok, cell51_ok, cell52_ok, cell53_ok, cell54_ok, cell55_ok,
    cell56_ok, cell57_ok, cell58_ok, cell59_ok, cell207_ok, cell208_ok, cell209_ok, cell210_ok,
    cell211_ok, cell212_ok, cell213_ok, cell214_ok, cell215_ok, cell216_ok, cell217_ok, cell218_ok,
    cell219_ok, cell220_ok, cell221_ok, cell222_ok, cell223_ok, cell224_ok, cell225_ok, cell226_ok,
    cell227_ok, cell228_ok, cell229_ok, cell230_ok, Bool.true_and]
  · decide +kernel

def slab3 : UpperSlab :=
  ⟨(NQ.ofFrac 4037 13248), (NQ.ofFrac 673 2208),
    [cell38, cell39, cell40, cell42, cell43, cell44, cell45, cell46,
    cell47, cell48, cell49, cell50, cell51, cell52, cell53, cell54,
    cell55, cell56, cell57, cell58, cell59, cell207, cell208, cell209,
    cell210, cell211, cell212, cell213, cell214, cell215, cell216, cell217,
    cell218, cell219, cell220, cell221, cell222, cell223, cell224, cell225,
    cell226, cell227, cell228, cell229, cell230]⟩

private theorem slab3_ok : rightSlabOK slab3 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab3, List.all_cons, List.all_nil, cell38_ok, cell39_ok, cell40_ok, cell42_ok, cell43_ok, cell44_ok, cell45_ok, cell46_ok,
    cell47_ok, cell48_ok, cell49_ok, cell50_ok, cell51_ok, cell52_ok, cell53_ok, cell54_ok,
    cell55_ok, cell56_ok, cell57_ok, cell58_ok, cell59_ok, cell207_ok, cell208_ok, cell209_ok,
    cell210_ok, cell211_ok, cell212_ok, cell213_ok, cell214_ok, cell215_ok, cell216_ok, cell217_ok,
    cell218_ok, cell219_ok, cell220_ok, cell221_ok, cell222_ok, cell223_ok, cell224_ok, cell225_ok,
    cell226_ok, cell227_ok, cell228_ok, cell229_ok, cell230_ok, Bool.true_and]
  · decide +kernel

def slab4 : UpperSlab :=
  ⟨(NQ.ofFrac 673 2208), (NQ.ofFrac 4039 13248),
    [cell60, cell61, cell62, cell63, cell65, cell66, cell67, cell68,
    cell69, cell70, cell71, cell72, cell73, cell74, cell75, cell76,
    cell77, cell78, cell79, cell80, cell231, cell232, cell233, cell234,
    cell235, cell236, cell237, cell238, cell239, cell240, cell241, cell242,
    cell243, cell244, cell245, cell246, cell247, cell248, cell249, cell250,
    cell251, cell252, cell253, cell254]⟩

private theorem slab4_ok : rightSlabOK slab4 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab4, List.all_cons, List.all_nil, cell60_ok, cell61_ok, cell62_ok, cell63_ok, cell65_ok, cell66_ok, cell67_ok, cell68_ok,
    cell69_ok, cell70_ok, cell71_ok, cell72_ok, cell73_ok, cell74_ok, cell75_ok, cell76_ok,
    cell77_ok, cell78_ok, cell79_ok, cell80_ok, cell231_ok, cell232_ok, cell233_ok, cell234_ok,
    cell235_ok, cell236_ok, cell237_ok, cell238_ok, cell239_ok, cell240_ok, cell241_ok, cell242_ok,
    cell243_ok, cell244_ok, cell245_ok, cell246_ok, cell247_ok, cell248_ok, cell249_ok, cell250_ok,
    cell251_ok, cell252_ok, cell253_ok, cell254_ok, Bool.true_and]
  · decide +kernel

def slab5 : UpperSlab :=
  ⟨(NQ.ofFrac 4039 13248), (NQ.ofFrac 505 1656),
    [cell60, cell61, cell62, cell64, cell65, cell66, cell67, cell68,
    cell69, cell70, cell71, cell72, cell73, cell74, cell75, cell76,
    cell77, cell78, cell79, cell80, cell231, cell232, cell233, cell234,
    cell235, cell236, cell237, cell238, cell239, cell240, cell241, cell242,
    cell243, cell244, cell245, cell246, cell247, cell248, cell249, cell250,
    cell251, cell252, cell253, cell254]⟩

private theorem slab5_ok : rightSlabOK slab5 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab5, List.all_cons, List.all_nil, cell60_ok, cell61_ok, cell62_ok, cell64_ok, cell65_ok, cell66_ok, cell67_ok, cell68_ok,
    cell69_ok, cell70_ok, cell71_ok, cell72_ok, cell73_ok, cell74_ok, cell75_ok, cell76_ok,
    cell77_ok, cell78_ok, cell79_ok, cell80_ok, cell231_ok, cell232_ok, cell233_ok, cell234_ok,
    cell235_ok, cell236_ok, cell237_ok, cell238_ok, cell239_ok, cell240_ok, cell241_ok, cell242_ok,
    cell243_ok, cell244_ok, cell245_ok, cell246_ok, cell247_ok, cell248_ok, cell249_ok, cell250_ok,
    cell251_ok, cell252_ok, cell253_ok, cell254_ok, Bool.true_and]
  · decide +kernel

def slab6 : UpperSlab :=
  ⟨(NQ.ofFrac 505 1656), (NQ.ofFrac 2021 6624),
    [cell81, cell82, cell83, cell84, cell85, cell86, cell87, cell88,
    cell89, cell90, cell91, cell92, cell93, cell94, cell95, cell96,
    cell97, cell98, cell99, cell100, cell255, cell256, cell257, cell258,
    cell259, cell260, cell261, cell262, cell263, cell264, cell265, cell266,
    cell267, cell268, cell269, cell270, cell271, cell272, cell273, cell274,
    cell275, cell276, cell277, cell278]⟩

private theorem slab6_ok : rightSlabOK slab6 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab6, List.all_cons, List.all_nil, cell81_ok, cell82_ok, cell83_ok, cell84_ok, cell85_ok, cell86_ok, cell87_ok, cell88_ok,
    cell89_ok, cell90_ok, cell91_ok, cell92_ok, cell93_ok, cell94_ok, cell95_ok, cell96_ok,
    cell97_ok, cell98_ok, cell99_ok, cell100_ok, cell255_ok, cell256_ok, cell257_ok, cell258_ok,
    cell259_ok, cell260_ok, cell261_ok, cell262_ok, cell263_ok, cell264_ok, cell265_ok, cell266_ok,
    cell267_ok, cell268_ok, cell269_ok, cell270_ok, cell271_ok, cell272_ok, cell273_ok, cell274_ok,
    cell275_ok, cell276_ok, cell277_ok, cell278_ok, Bool.true_and]
  · decide +kernel

def slab7 : UpperSlab :=
  ⟨(NQ.ofFrac 2021 6624), (NQ.ofFrac 337 1104),
    [cell101, cell102, cell103, cell104, cell105, cell106, cell107, cell108,
    cell109, cell110, cell111, cell112, cell113, cell114, cell115, cell116,
    cell117, cell118, cell119, cell279, cell280, cell281, cell282, cell283,
    cell284, cell285, cell286, cell287, cell288, cell289, cell290, cell291,
    cell292, cell293, cell294, cell295, cell296, cell297, cell298, cell299,
    cell300, cell301, cell302]⟩

private theorem slab7_ok : rightSlabOK slab7 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab7, List.all_cons, List.all_nil, cell101_ok, cell102_ok, cell103_ok, cell104_ok, cell105_ok, cell106_ok, cell107_ok, cell108_ok,
    cell109_ok, cell110_ok, cell111_ok, cell112_ok, cell113_ok, cell114_ok, cell115_ok, cell116_ok,
    cell117_ok, cell118_ok, cell119_ok, cell279_ok, cell280_ok, cell281_ok, cell282_ok, cell283_ok,
    cell284_ok, cell285_ok, cell286_ok, cell287_ok, cell288_ok, cell289_ok, cell290_ok, cell291_ok,
    cell292_ok, cell293_ok, cell294_ok, cell295_ok, cell296_ok, cell297_ok, cell298_ok, cell299_ok,
    cell300_ok, cell301_ok, cell302_ok, Bool.true_and]
  · decide +kernel

def slab8 : UpperSlab :=
  ⟨(NQ.ofFrac 337 1104), (NQ.ofFrac 2023 6624),
    [cell120, cell121, cell122, cell123, cell124, cell125, cell126, cell127,
    cell128, cell129, cell130, cell131, cell132, cell133, cell134, cell135,
    cell136, cell137, cell138, cell303, cell304, cell305, cell306, cell307,
    cell308, cell309, cell310, cell311, cell312, cell313, cell314, cell315,
    cell316, cell317, cell318, cell319, cell320, cell321, cell322, cell323,
    cell324, cell325, cell326]⟩

private theorem slab8_ok : rightSlabOK slab8 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab8, List.all_cons, List.all_nil, cell120_ok, cell121_ok, cell122_ok, cell123_ok, cell124_ok, cell125_ok, cell126_ok, cell127_ok,
    cell128_ok, cell129_ok, cell130_ok, cell131_ok, cell132_ok, cell133_ok, cell134_ok, cell135_ok,
    cell136_ok, cell137_ok, cell138_ok, cell303_ok, cell304_ok, cell305_ok, cell306_ok, cell307_ok,
    cell308_ok, cell309_ok, cell310_ok, cell311_ok, cell312_ok, cell313_ok, cell314_ok, cell315_ok,
    cell316_ok, cell317_ok, cell318_ok, cell319_ok, cell320_ok, cell321_ok, cell322_ok, cell323_ok,
    cell324_ok, cell325_ok, cell326_ok, Bool.true_and]
  · decide +kernel

def slab9 : UpperSlab :=
  ⟨(NQ.ofFrac 2023 6624), (NQ.ofFrac 11 36),
    [cell139, cell140, cell141, cell142, cell143, cell144, cell145, cell146,
    cell147, cell148, cell149, cell150, cell151, cell152, cell153, cell154,
    cell155, cell156, cell157, cell158, cell327, cell328, cell329, cell330,
    cell331, cell332, cell333, cell334, cell335, cell336, cell337, cell338,
    cell339, cell340, cell341, cell342, cell343, cell344, cell345, cell346,
    cell347, cell348, cell349, cell350]⟩

private theorem slab9_ok : rightSlabOK slab9 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [slab9, List.all_cons, List.all_nil, cell139_ok, cell140_ok, cell141_ok, cell142_ok, cell143_ok, cell144_ok, cell145_ok, cell146_ok,
    cell147_ok, cell148_ok, cell149_ok, cell150_ok, cell151_ok, cell152_ok, cell153_ok, cell154_ok,
    cell155_ok, cell156_ok, cell157_ok, cell158_ok, cell327_ok, cell328_ok, cell329_ok, cell330_ok,
    cell331_ok, cell332_ok, cell333_ok, cell334_ok, cell335_ok, cell336_ok, cell337_ok, cell338_ok,
    cell339_ok, cell340_ok, cell341_ok, cell342_ok, cell343_ok, cell344_ok, cell345_ok, cell346_ok,
    cell347_ok, cell348_ok, cell349_ok, cell350_ok, Bool.true_and]
  · decide +kernel

def rightSlabs : List UpperSlab :=
  [slab0, slab1, slab2, slab3, slab4, slab5, slab6, slab7,
    slab8, slab9]

theorem rightSlabs_ok : ∀ S ∈ rightSlabs, rightSlabOK S = true := by
  intro S hS
  simp only [rightSlabs, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem rightCover_ok : MovingCells.cutoffCover (NQ.ofFrac 11 36)
    (rightSlabs.map fun S => (S.lo, S.hi)) (NQ.ofFrac 7 23) = true := by decide +kernel

end Erdos361.Certificates.Row26Right.RectangleUpper
