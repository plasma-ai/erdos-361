module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells8 : List ScaleCell := [
  ⟨(NQ.ofFrac 1902049539 41318536000), (NQ.ofFrac 22947310751 495822432000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 295130907007 2065926800000), (NQ.ofFrac 295130907007 2065926800000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 22947310751 661096576000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 22947310751 2727023376000),
    selectedRow (.prefix 4) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 274551911 41318536000)]⟩,
  ⟨(NQ.ofFrac 22947310751 495822432000), (NQ.ofFrac 11535013517 247911216000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 1189727349253 8263707200000), (NQ.ofFrac 1189727349253 8263707200000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 11535013517 330548288000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 11535013517 1363511688000),
    selectedRow (.prefix 4) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3171906649 495822432000)]⟩,
  ⟨(NQ.ofFrac 11535013517 247911216000), (NQ.ofFrac 7730914439 165274144000), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 599465535239 4131853600000), (NQ.ofFrac 599465535239 4131853600000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 23192743317 661096576000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7730914439 909007792000),
    selectedRow (.prefix 4) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6172930483 991644864000)]⟩,
  ⟨(NQ.ofFrac 7730914439 165274144000), (NQ.ofFrac 79 1680), 6, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 172590684529 1180529600000), (NQ.ofFrac 172590684529 1180529600000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 2240),
    selectedRow (.quarter 1 3 4) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79 5880),
    selectedRow (.prefix 5) [5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 59692669 70831776000)]⟩,
  ⟨(NQ.ofFrac 79 1680), (NQ.ofFrac 124120371 2582408500), 5, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 51559 350000), (NQ.ofFrac 51559 350000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 372361113 10329634000),
    selectedRow (.quarter 1 3 4) [3, 4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 124120371 9038429750)]⟩,
  ⟨(NQ.ofFrac 124120371 2582408500), (NQ.ofFrac 4980309291 103296340000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 53676699883 516481700000), (NQ.ofFrac 53676699883 516481700000), (NQ.ofFrac 107358564583 516481700000), (NQ.ofFrac 107358564583 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4980309291 413185360000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 53676699883 516481700000), (NQ.ofFrac 53676699883 516481700000), (NQ.ofFrac 107358564583 516481700000), (NQ.ofFrac 107358564583 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4980309291 206592680000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1660103097 206592680000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 79148467 14461487600)]⟩,
  ⟨(NQ.ofFrac 4980309291 103296340000), (NQ.ofFrac 2497901871 51648170000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 107895705551 1032963400000), (NQ.ofFrac 107895705551 1032963400000), (NQ.ofFrac 3371902199 16140053125), (NQ.ofFrac 3371902199 16140053125)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2497901871 206592680000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 107895705551 1032963400000), (NQ.ofFrac 107895705551 1032963400000), (NQ.ofFrac 3371902199 16140053125), (NQ.ofFrac 3371902199 16140053125)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2497901871 103296340000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 832633957 103296340000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6161438399 1156919008000)]⟩,
  ⟨(NQ.ofFrac 2497901871 51648170000), (NQ.ofFrac 5011298193 103296340000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 13554751417 129120425000), (NQ.ofFrac 13554751417 129120425000), (NQ.ofFrac 108443176153 516481700000), (NQ.ofFrac 108443176153 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5011298193 413185360000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 13554751417 129120425000), (NQ.ofFrac 13554751417 129120425000), (NQ.ofFrac 108443176153 516481700000), (NQ.ofFrac 108443176153 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5011298193 206592680000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1670432731 206592680000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2995499719 578459504000)]⟩,
  ⟨(NQ.ofFrac 5011298193 103296340000), (NQ.ofFrac 1256698161 25824085000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 108980317121 1032963400000), (NQ.ofFrac 108980317121 1032963400000), (NQ.ofFrac 54492740969 258240850000), (NQ.ofFrac 54492740969 258240850000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1256698161 103296340000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 108980317121 1032963400000), (NQ.ofFrac 108980317121 1032963400000), (NQ.ofFrac 54492740969 258240850000), (NQ.ofFrac 54492740969 258240850000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1256698161 51648170000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 418899387 51648170000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5820560477 1156919008000)]⟩,
  ⟨(NQ.ofFrac 1256698161 25824085000), (NQ.ofFrac 1008457419 20659268000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 54761311453 516481700000), (NQ.ofFrac 54761311453 516481700000), (NQ.ofFrac 109527787723 516481700000), (NQ.ofFrac 109527787723 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1008457419 82637072000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 54761311453 516481700000), (NQ.ofFrac 54761311453 516481700000), (NQ.ofFrac 109527787723 516481700000), (NQ.ofFrac 109527787723 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1008457419 41318536000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 336152473 41318536000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1412530379 289229752000)]⟩,
  ⟨(NQ.ofFrac 1008457419 20659268000), (NQ.ofFrac 2528890773 51648170000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 110064928691 1032963400000), (NQ.ofFrac 110064928691 1032963400000), (NQ.ofFrac 27517523377 129120425000), (NQ.ofFrac 27517523377 129120425000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2528890773 206592680000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 110064928691 1032963400000), (NQ.ofFrac 110064928691 1032963400000), (NQ.ofFrac 27517523377 129120425000), (NQ.ofFrac 27517523377 129120425000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2528890773 103296340000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 842963591 103296340000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 157315561 33054828800)]⟩,
  ⟨(NQ.ofFrac 2528890773 51648170000), (NQ.ofFrac 5073275997 103296340000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 27651808619 258240850000), (NQ.ofFrac 27651808619 258240850000), (NQ.ofFrac 110612399293 516481700000), (NQ.ofFrac 110612399293 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5073275997 413185360000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 27651808619 258240850000), (NQ.ofFrac 27651808619 258240850000), (NQ.ofFrac 110612399293 516481700000), (NQ.ofFrac 110612399293 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5073275997 206592680000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1691091999 206592680000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 385541677 82637072000)]⟩,
  ⟨(NQ.ofFrac 5073275997 103296340000), (NQ.ofFrac 318048153 6456021250), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 111149540261 1032963400000), (NQ.ofFrac 111149540261 1032963400000), (NQ.ofFrac 55577352539 258240850000), (NQ.ofFrac 55577352539 258240850000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 318048153 25824085000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 111149540261 1032963400000), (NQ.ofFrac 111149540261 1032963400000), (NQ.ofFrac 55577352539 258240850000), (NQ.ofFrac 55577352539 258240850000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 318048153 12912042500),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 106016051 12912042500),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 755588903 165274144000)]⟩
]

end Erdos361.Certificates.Row1Middle
