module

public import Erdos361.Certificates.Row1Middle.Types

/-! # Row 1 middle cells -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def cells9 : List ScaleCell := [
  ⟨(NQ.ofFrac 318048153 6456021250), (NQ.ofFrac 5104264899 103296340000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 55845923023 516481700000), (NQ.ofFrac 55845923023 516481700000), (NQ.ofFrac 111697010863 516481700000), (NQ.ofFrac 111697010863 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5104264899 413185360000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 55845923023 516481700000), (NQ.ofFrac 55845923023 516481700000), (NQ.ofFrac 111697010863 516481700000), (NQ.ofFrac 111697010863 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5104264899 206592680000),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1701421633 206592680000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 185023613 41318536000)]⟩,
  ⟨(NQ.ofFrac 5104264899 103296340000), (NQ.ofFrac 102395187 2065926800), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 112234151831 1032963400000), (NQ.ofFrac 112234151831 1032963400000), (NQ.ofFrac 14029914581 64560212500), (NQ.ofFrac 14029914581 64560212500)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 102395187 8263707200),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 112234151831 1032963400000), (NQ.ofFrac 112234151831 1032963400000), (NQ.ofFrac 14029914581 64560212500), (NQ.ofFrac 14029914581 64560212500)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 102395187 4131853600),
    selectedRow (.physicalPure 7) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 34131729 4131853600),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 724600001 165274144000)]⟩,
  ⟨(NQ.ofFrac 102395187 2065926800), (NQ.ofFrac 2063398191 41318536000), 5, [
    selectedRow (.highPower6 2 2) [2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2063398191 113625974000),
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 6190194573 227251948000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 14182111 3305482880)]⟩,
  ⟨(NQ.ofFrac 2063398191 41318536000), (NQ.ofFrac 1039446321 20659268000), 5, [
    selectedRow (.highPower6 2 2) [2, 3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1039446321 56812987000),
    selectedRow (.movingHalf 1 0 1) [0, 1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3118338963 113625974000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 268147769 66109657600)]⟩,
  ⟨(NQ.ofFrac 1039446321 20659268000), (NQ.ofFrac 263735193 5164817000), 5, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 167460302591 1032963400000), (NQ.ofFrac 167460302591 1032963400000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 791205579 20659268000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 263735193 18076859500),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 33458948863 8676892560000)]⟩,
  ⟨(NQ.ofFrac 263735193 5164817000), (NQ.ofFrac 1070435223 20659268000), 5, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 85473277033 516481700000), (NQ.ofFrac 85473277033 516481700000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 3211305669 82637072000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 1070435223 72307438000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 31078429 9038429750)]⟩,
  ⟨(NQ.ofFrac 1070435223 20659268000), (NQ.ofFrac 542964837 10329634000), 5, [
    selectedRow (.saturatedFourth 3 0 ⟨(NQ.ofFrac 174432805541 1032963400000), (NQ.ofFrac 174432805541 1032963400000), (NQ.ofFrac 79 280), (NQ.ofFrac 79 280)⟩) [0, 1, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 1628894511 41318536000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 542964837 36153719000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 920547931 309889020000)]⟩,
  ⟨(NQ.ofFrac 542964837 10329634000), (NQ.ofFrac 21734087931 413185360000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 123627738133 516481700000), (NQ.ofFrac 123627738133 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 21734087931 1652741440000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 123627738133 516481700000), (NQ.ofFrac 123627738133 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 21734087931 826370720000),
    selectedRow (.physicalPure 8) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 65202263793 9090077920000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 437032289 154944510000)]⟩,
  ⟨(NQ.ofFrac 542964837 10329634000), (NQ.ofFrac 10874791191 206592680000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 123627738133 516481700000), (NQ.ofFrac 123627738133 516481700000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10874791191 826370720000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 30905643329 258240850000), (NQ.ofFrac 123627738133 516481700000), (NQ.ofFrac 123627738133 516481700000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10874791191 413185360000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 10874791191 723074380000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5536629797 1859334120000)]⟩,
  ⟨(NQ.ofFrac 10874791191 206592680000), (NQ.ofFrac 21765076833 413185360000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247797782051 1032963400000), (NQ.ofFrac 247797782051 1032963400000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 21765076833 1652741440000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247797782051 1032963400000), (NQ.ofFrac 247797782051 1032963400000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 21765076833 826370720000),
    selectedRow (.physicalPure 8) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 65295230499 9090077920000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5423219281 1859334120000)]⟩,
  ⟨(NQ.ofFrac 10874791191 206592680000), (NQ.ofFrac 5445142821 103296340000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247797782051 1032963400000), (NQ.ofFrac 247797782051 1032963400000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5445142821 413185360000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247787452417 2065926800000), (NQ.ofFrac 247797782051 1032963400000), (NQ.ofFrac 247797782051 1032963400000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5445142821 206592680000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 5445142821 361537190000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 5423219281 1859334120000)]⟩,
  ⟨(NQ.ofFrac 5445142821 103296340000), (NQ.ofFrac 4359213147 82637072000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 62085021959 258240850000), (NQ.ofFrac 62085021959 258240850000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4359213147 330548288000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 62085021959 258240850000), (NQ.ofFrac 62085021959 258240850000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 4359213147 165274144000),
    selectedRow (.physicalPure 8) [3] [] (NQ.ofFrac 1 1) (NQ.ofFrac 13077639441 1818015584000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2641884611 929667060000)]⟩,
  ⟨(NQ.ofFrac 5445142821 103296340000), (NQ.ofFrac 10905780093 206592680000), 5, [
    selectedRow (.saturatedFourth 1 1 ⟨(NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 62085021959 258240850000), (NQ.ofFrac 62085021959 258240850000)⟩) [1] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10905780093 826370720000),
    selectedRow (.saturatedDouble 1 0 2 ⟨(NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 124164879101 1032963400000), (NQ.ofFrac 62085021959 258240850000), (NQ.ofFrac 62085021959 258240850000)⟩) [0, 2] [] (NQ.ofFrac 1 1) (NQ.ofFrac 10905780093 413185360000),
    selectedRow (.quarter 1 3 3) [3, 3] [] (NQ.ofFrac 1 2) (NQ.ofFrac 10905780093 723074380000),
    selectedRow (.prefix 4) [4] [] (NQ.ofFrac 1 1) (NQ.ofFrac 2641884611 929667060000)]⟩
]

end Erdos361.Certificates.Row1Middle
