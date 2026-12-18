module

public import Erdos361.Certificates.Row5PairCaps.Order11Part0
public import Erdos361.Certificates.Row5PairCaps.Order11Part1
public import Erdos361.Certificates.Row5PairCaps.Order11Part2
public import Erdos361.Certificates.Row5PairCaps.Order11Part3
public import Erdos361.Certificates.Row5PairCaps.Order13Part0
public import Erdos361.Certificates.Row5PairCaps.Order13Part1
public import Erdos361.Certificates.Row5PairCaps.Order13Part2
public import Erdos361.Certificates.Row5PairCaps.Order13Part3
public import Erdos361.Certificates.Row5PairCaps.Order13Part4
public import Erdos361.Certificates.Row5PairCaps.Order13Part5
public import Erdos361.Certificates.Row5PairCaps.Order13Part6
public import Erdos361.Certificates.Row5PairCaps.Order13Part7
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part0
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part1
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part2
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part3
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part4
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part5
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part6
public import Erdos361.Certificates.Row5PairCaps.SmallOrder13Part7

/-! # The complete prime receiver tables -/

@[expose] public section

namespace Erdos361.Certificates.Row5PairCaps

open Cert6C

def table11 : List (List Branch) := [
  block11_00,
  block11_01,
  block11_02,
  block11_03,
  block11_04,
  block11_05,
  block11_06,
  block11_07,
  block11_08,
  block11_09,
  block11_10,
  block11_11,
  block11_12,
  block11_13,
  block11_14,
  block11_15]

private theorem table11_domain : domainOK 11 table11 = true := by decide +kernel

theorem table11_ok : checkTable 11 table11 = true := by
  change (domainOK 11 table11 && table11.all (checkBlock 11)) = true
  rw [table11_domain]
  simp only [table11, List.all_cons, List.all_nil, Bool.and_true,
    block11_00_ok,
    block11_01_ok,
    block11_02_ok,
    block11_03_ok,
    block11_04_ok,
    block11_05_ok,
    block11_06_ok,
    block11_07_ok,
    block11_08_ok,
    block11_09_ok,
    block11_10_ok,
    block11_11_ok,
    block11_12_ok,
    block11_13_ok,
    block11_14_ok,
    block11_15_ok]

def table13 : List (List Branch) := [
  block13_00,
  block13_01,
  block13_02,
  block13_03,
  block13_04,
  block13_05,
  block13_06,
  block13_07,
  block13_08,
  block13_09,
  block13_10,
  block13_11,
  block13_12,
  block13_13,
  block13_14,
  block13_15,
  block13_16,
  block13_17,
  block13_18,
  block13_19,
  block13_20,
  block13_21,
  block13_22,
  block13_23,
  block13_24,
  block13_25,
  block13_26,
  block13_27,
  block13_28,
  block13_29,
  block13_30,
  block13_31]

private theorem table13_domain : domainOK 13 table13 = true := by decide +kernel

theorem table13_ok : checkTable 13 table13 = true := by
  change (domainOK 13 table13 && table13.all (checkBlock 13)) = true
  rw [table13_domain]
  simp only [table13, List.all_cons, List.all_nil, Bool.and_true,
    block13_00_ok,
    block13_01_ok,
    block13_02_ok,
    block13_03_ok,
    block13_04_ok,
    block13_05_ok,
    block13_06_ok,
    block13_07_ok,
    block13_08_ok,
    block13_09_ok,
    block13_10_ok,
    block13_11_ok,
    block13_12_ok,
    block13_13_ok,
    block13_14_ok,
    block13_15_ok,
    block13_16_ok,
    block13_17_ok,
    block13_18_ok,
    block13_19_ok,
    block13_20_ok,
    block13_21_ok,
    block13_22_ok,
    block13_23_ok,
    block13_24_ok,
    block13_25_ok,
    block13_26_ok,
    block13_27_ok,
    block13_28_ok,
    block13_29_ok,
    block13_30_ok,
    block13_31_ok]

def smallTable13 : List (List Branch) := [
  smallBlock13_00,
  smallBlock13_01,
  smallBlock13_02,
  smallBlock13_03,
  smallBlock13_04,
  smallBlock13_05,
  smallBlock13_06,
  smallBlock13_07,
  smallBlock13_08,
  smallBlock13_09,
  smallBlock13_10,
  smallBlock13_11,
  smallBlock13_12,
  smallBlock13_13,
  smallBlock13_14,
  smallBlock13_15,
  smallBlock13_16,
  smallBlock13_17,
  smallBlock13_18,
  smallBlock13_19,
  smallBlock13_20,
  smallBlock13_21,
  smallBlock13_22,
  smallBlock13_23,
  smallBlock13_24,
  smallBlock13_25,
  smallBlock13_26,
  smallBlock13_27,
  smallBlock13_28,
  smallBlock13_29,
  smallBlock13_30,
  smallBlock13_31]

private theorem smallTable13_domain : domainOK 13 smallTable13 = true := by decide +kernel

theorem smallTable13_ok : checkSmallTable smallTable13 = true := by
  change (domainOK 13 smallTable13 && smallTable13.all (checkSmallBlock)) = true
  rw [smallTable13_domain]
  simp only [smallTable13, List.all_cons, List.all_nil, Bool.and_true,
    smallBlock13_00_ok,
    smallBlock13_01_ok,
    smallBlock13_02_ok,
    smallBlock13_03_ok,
    smallBlock13_04_ok,
    smallBlock13_05_ok,
    smallBlock13_06_ok,
    smallBlock13_07_ok,
    smallBlock13_08_ok,
    smallBlock13_09_ok,
    smallBlock13_10_ok,
    smallBlock13_11_ok,
    smallBlock13_12_ok,
    smallBlock13_13_ok,
    smallBlock13_14_ok,
    smallBlock13_15_ok,
    smallBlock13_16_ok,
    smallBlock13_17_ok,
    smallBlock13_18_ok,
    smallBlock13_19_ok,
    smallBlock13_20_ok,
    smallBlock13_21_ok,
    smallBlock13_22_ok,
    smallBlock13_23_ok,
    smallBlock13_24_ok,
    smallBlock13_25_ok,
    smallBlock13_26_ok,
    smallBlock13_27_ok,
    smallBlock13_28_ok,
    smallBlock13_29_ok,
    smallBlock13_30_ok,
    smallBlock13_31_ok]

end Erdos361.Certificates.Row5PairCaps
