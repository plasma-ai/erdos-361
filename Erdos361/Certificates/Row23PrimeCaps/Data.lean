module

public import Erdos361.Certificates.Row23PrimeCaps.Order11Part0
public import Erdos361.Certificates.Row23PrimeCaps.Order11Part1
public import Erdos361.Certificates.Row23PrimeCaps.Order11Part2
public import Erdos361.Certificates.Row23PrimeCaps.Order11Part3
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part0
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part1
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part2
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part3
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part4
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part5
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part6
public import Erdos361.Certificates.Row23PrimeCaps.Order13Part7

/-! # The complete moving-cutoff prime receiver tables -/

@[expose] public section

namespace Erdos361.Certificates.Row23PrimeCaps

open Cert6C

def rampTable11 : List (List Branch) := [
  rampBlock11_00,
  rampBlock11_01,
  rampBlock11_02,
  rampBlock11_03,
  rampBlock11_04,
  rampBlock11_05,
  rampBlock11_06,
  rampBlock11_07,
  rampBlock11_08,
  rampBlock11_09,
  rampBlock11_10,
  rampBlock11_11,
  rampBlock11_12,
  rampBlock11_13,
  rampBlock11_14,
  rampBlock11_15]

private theorem rampTable11_domain : domainOK 11 rampTable11 = true := by decide +kernel

theorem rampTable11_ok : checkRampTable 11 rampTable11 = true := by
  change (domainOK 11 rampTable11 && rampTable11.all (checkRampBlock 11)) = true
  rw [rampTable11_domain]
  simp only [rampTable11, List.all_cons, List.all_nil, Bool.and_true,
    rampBlock11_00_ok,
    rampBlock11_01_ok,
    rampBlock11_02_ok,
    rampBlock11_03_ok,
    rampBlock11_04_ok,
    rampBlock11_05_ok,
    rampBlock11_06_ok,
    rampBlock11_07_ok,
    rampBlock11_08_ok,
    rampBlock11_09_ok,
    rampBlock11_10_ok,
    rampBlock11_11_ok,
    rampBlock11_12_ok,
    rampBlock11_13_ok,
    rampBlock11_14_ok,
    rampBlock11_15_ok]

def rampTable13 : List (List Branch) := [
  rampBlock13_00,
  rampBlock13_01,
  rampBlock13_02,
  rampBlock13_03,
  rampBlock13_04,
  rampBlock13_05,
  rampBlock13_06,
  rampBlock13_07,
  rampBlock13_08,
  rampBlock13_09,
  rampBlock13_10,
  rampBlock13_11,
  rampBlock13_12,
  rampBlock13_13,
  rampBlock13_14,
  rampBlock13_15,
  rampBlock13_16,
  rampBlock13_17,
  rampBlock13_18,
  rampBlock13_19,
  rampBlock13_20,
  rampBlock13_21,
  rampBlock13_22,
  rampBlock13_23,
  rampBlock13_24,
  rampBlock13_25,
  rampBlock13_26,
  rampBlock13_27,
  rampBlock13_28,
  rampBlock13_29,
  rampBlock13_30,
  rampBlock13_31]

private theorem rampTable13_domain : domainOK 13 rampTable13 = true := by decide +kernel

theorem rampTable13_ok : checkRampTable 13 rampTable13 = true := by
  change (domainOK 13 rampTable13 && rampTable13.all (checkRampBlock 13)) = true
  rw [rampTable13_domain]
  simp only [rampTable13, List.all_cons, List.all_nil, Bool.and_true,
    rampBlock13_00_ok,
    rampBlock13_01_ok,
    rampBlock13_02_ok,
    rampBlock13_03_ok,
    rampBlock13_04_ok,
    rampBlock13_05_ok,
    rampBlock13_06_ok,
    rampBlock13_07_ok,
    rampBlock13_08_ok,
    rampBlock13_09_ok,
    rampBlock13_10_ok,
    rampBlock13_11_ok,
    rampBlock13_12_ok,
    rampBlock13_13_ok,
    rampBlock13_14_ok,
    rampBlock13_15_ok,
    rampBlock13_16_ok,
    rampBlock13_17_ok,
    rampBlock13_18_ok,
    rampBlock13_19_ok,
    rampBlock13_20_ok,
    rampBlock13_21_ok,
    rampBlock13_22_ok,
    rampBlock13_23_ok,
    rampBlock13_24_ok,
    rampBlock13_25_ok,
    rampBlock13_26_ok,
    rampBlock13_27_ok,
    rampBlock13_28_ok,
    rampBlock13_29_ok,
    rampBlock13_30_ok,
    rampBlock13_31_ok]

end Erdos361.Certificates.Row23PrimeCaps
