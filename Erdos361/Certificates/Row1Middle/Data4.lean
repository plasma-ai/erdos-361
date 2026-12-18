module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells4 : List ScaleCell := [
  ⟨(NQ.ofFrac 7507330507 206592680000), (NQ.ofFrac 1878123831 51648170000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 8138536601 878018890000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1878123831 95918030000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1878123831 180768595000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1878123831 180768595000)]⟩,
  ⟨(NQ.ofFrac 1878123831 51648170000), (NQ.ofFrac 7517660141 206592680000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 97729581833 10536226680000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7517660141 383672120000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7517660141 723074380000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7517660141 723074380000)]⟩,
  ⟨(NQ.ofFrac 7517660141 206592680000), (NQ.ofFrac 3761412479 103296340000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 48898362227 5268113340000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3761412479 191836060000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3761412479 361537190000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3761412479 361537190000)]⟩,
  ⟨(NQ.ofFrac 3761412479 103296340000), (NQ.ofFrac 301119591 8263707200), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1304851561 140483022400),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 301119591 15346884800),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 301119591 28922975200),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 301119591 28922975200)]⟩,
  ⟨(NQ.ofFrac 301119591 8263707200), (NQ.ofFrac 235411081 6456021250), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3060344053 329257083750),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 235411081 11989753750),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 235411081 22596074375),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 235411081 22596074375)]⟩,
  ⟨(NQ.ofFrac 235411081 6456021250), (NQ.ofFrac 7538319409 206592680000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 97998152317 10536226680000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7538319409 383672120000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7538319409 723074380000),
    selectedRow (.quarter 1 3 6) [3, 6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7538319409 723074380000)]⟩,
  ⟨(NQ.ofFrac 7538319409 206592680000), (NQ.ofFrac 3771742113 103296340000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3771742113 568129870000),
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 16344215823 1756037780000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3771742113 191836060000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3771742113 361537190000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5520413137 1652741440000)]⟩,
  ⟨(NQ.ofFrac 3771742113 103296340000), (NQ.ofFrac 7548649043 206592680000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7548649043 1136259740000),
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5772496327 619778040000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 580665311 29513240000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 7548649043 723074380000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2742129709 826370720000)]⟩,
  ⟨(NQ.ofFrac 7548649043 206592680000), (NQ.ofFrac 377690693 10329634000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 377690693 56812987000),
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4909979009 526811334000),
    selectedRow .strongerHalf [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 377690693 19183606000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 377690693 36153719000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5448105699 1652741440000)]⟩,
  ⟨(NQ.ofFrac 377690693 10329634000), (NQ.ofFrac 760546203 20659268000), 7, [
    selectedRow (.strongerFourth 13 51 1 1) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3295700213 351207556000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2281638609 113625974000),
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 760546203 113625974000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 760546203 72307438000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 270597599 82637072000)]⟩,
  ⟨(NQ.ofFrac 760546203 20659268000), (NQ.ofFrac 1526257223 41318536000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1526257223 227251948000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 4578771669 227251948000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 42847060483 516481700000), (NQ.ofFrac 301056921581 3615371900000), (NQ.ofFrac 85699285783 516481700000), (NQ.ofFrac 301077580849 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1526257223 41318536000),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1526257223 144614876000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 505041479 165274144000)]⟩,
  ⟨(NQ.ofFrac 1526257223 41318536000), (NQ.ofFrac 38285551 1032963400), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 38285551 5681298700),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 114856653 5681298700),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 43105301333 516481700000), (NQ.ofFrac 43105301333 516481700000), (NQ.ofFrac 86215767483 516481700000), (NQ.ofFrac 301335821699 1549445100000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 38285551 1032963400),
    selectedRow (.quarter 1 4 5) [4, 5] [] (NQ.ofFrac 1 1) (NQ.ofFrac 38285551 3615371900),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 973929239 330548288000)]⟩,
  ⟨(NQ.ofFrac 38285551 1032963400), (NQ.ofFrac 1536586857 41318536000), 7, [
    selectedRow (.highPower6 1 3) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1536586857 227251948000),
    selectedRow (.movingHalf 1 0 2) [0, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 4609760571 227251948000),
    selectedRow (.saturatedDouble 2 0 1 ⟨(NQ.ofFrac 43363542183 516481700000), (NQ.ofFrac 43363542183 516481700000), (NQ.ofFrac 86732249183 516481700000), (NQ.ofFrac 100531354183 516481700000)⟩) [0, 1, 1, 2] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1536586857 41318536000),
    selectedRow (.quarter 2 4 4) [4, 5, 4, 5] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1536586857 72307438000),
    selectedRow (.prefix 6) [6] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5861097 2065926800)]⟩
]

end Erdos361.Certificates.Row1Middle
