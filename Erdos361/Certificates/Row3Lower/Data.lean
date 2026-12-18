module

public import Erdos361.Certificates.Row3Lower.Checker

/-! # Generated certificate trees for the lower scale cover of Row 3 -/

@[expose] public section

namespace Erdos361.Certificates.Row3Lower

def cell0 : Cell := ⟨11 / 500, 89 / 4000, 2, 26⟩

def tree0 : Tree :=
  (.split ⟨16, 2, 8⟩
    (.leaf 1 [
      (.pair 2 1 0 10, 1),
      (.pair 2 1 2 8, 1),
      (.pair 3 1 4 22, 1),
      (.pair 3 1 6 20, 1),
      (.pair 3 1 12 14, 1),
      (.physical ⟨24, 2, 25⟩, 1),
      (.infinite ⟨16, 2, 8⟩, 1)])
    (.leaf 1 [
      (.pair 2 1 0 10, 1),
      (.pair 3 1 2 23, 1),
      (.pair 3 1 4 21, 1),
      (.pair 3 1 6 19, 1),
      (.pair 3 1 8 17, 1),
      (.pair 3 1 12 14, 1),
      (.physical ⟨25, 1, 34⟩, 1),
      (.finite ⟨16, 2, 8⟩ 16, 1)]))

theorem cell0_ok : cellOK cell0 = true := by decide +kernel

theorem tree0_ok : treeOK cell0 [] tree0 = true := by decide +kernel

def cell1 : Cell := ⟨89 / 4000, 9 / 400, 2, 26⟩

def tree1 : Tree :=
  (.split ⟨14, 2, 7⟩
    (.split ⟨18, 2, 10⟩
      (.leaf 2 [
        (.translate 20, 1),
        (.translate 21, 1),
        (.translate 22, 2),
        (.translate 23, 2),
        (.pair 2 1 0 12, 1),
        (.pair 2 1 4 6, 1),
        (.pair 3 1 10 16, 1),
        (.pair 3 1 12 14, 1),
        (.pair 2 2 0 8, 1),
        (.pair 2 2 2 6, 1),
        (.physical ⟨24, 2, 27⟩, 2),
        (.infinite ⟨14, 2, 7⟩, 1),
        (.infinite ⟨18, 2, 10⟩, 3)])
      (.leaf 2 [
        (.pair 2 1 0 10, 1),
        (.pair 3 1 2 23, 1),
        (.pair 3 1 4 21, 1),
        (.pair 3 1 4 22, 1),
        (.pair 3 1 6 19, 1),
        (.pair 3 1 6 20, 1),
        (.pair 3 1 8 18, 1),
        (.pair 3 1 12 14, 1),
        (.pair 3 1 12 16, 1),
        (.pair 2 2 0 8, 1),
        (.physical ⟨24, 2, 27⟩, 1),
        (.infinite ⟨14, 2, 7⟩, 1),
        (.finite ⟨18, 2, 10⟩ 18, 1),
        (.finiteShort ⟨18, 2, 10⟩ 25, 1)]))
    (.leaf 1 [
      (.pair 2 1 0 10, 1),
      (.pair 3 1 2 23, 1),
      (.pair 3 1 4 21, 1),
      (.pair 3 1 6 19, 1),
      (.pair 3 1 8 17, 1),
      (.pair 3 1 12 14, 1),
      (.physical ⟨25, 1, 38⟩, 1),
      (.finite ⟨14, 2, 7⟩ 16, 1)]))

theorem cell1_ok : cellOK cell1 = true := by decide +kernel

theorem tree1_ok : treeOK cell1 [] tree1 = true := by decide +kernel

def cell2 : Cell := ⟨9 / 400, 91 / 4000, 2, 26⟩

def tree2 : Tree :=
  (.leaf 2 [
    (.pair 3 1 0 24, 2),
    (.pair 3 1 2 22, 2),
    (.pair 3 1 4 20, 2),
    (.pair 3 1 6 18, 2),
    (.pair 3 1 8 16, 2),
    (.pair 3 1 10 14, 2),
    (.pair 3 1 12 12, 1)])

theorem cell2_ok : cellOK cell2 = true := by decide +kernel

theorem tree2_ok : treeOK cell2 [] tree2 = true := by decide +kernel

def cell3 : Cell := ⟨91 / 4000, 23 / 1000, 2, 25⟩

def tree3 : Tree :=
  (.leaf 2 [
    (.pair 3 1 0 24, 2),
    (.pair 3 1 2 22, 2),
    (.pair 3 1 4 20, 2),
    (.pair 3 1 6 18, 2),
    (.pair 3 1 8 16, 2),
    (.pair 3 1 10 14, 2),
    (.pair 3 1 12 12, 1)])

theorem cell3_ok : cellOK cell3 = true := by decide +kernel

theorem tree3_ok : treeOK cell3 [] tree3 = true := by decide +kernel

def cell4 : Cell := ⟨23 / 1000, 93 / 4000, 2, 25⟩

def tree4 : Tree :=
  (.leaf 1 [
    (.pair 2 1 0 12, 1),
    (.pair 3 1 2 22, 1),
    (.pair 3 1 4 20, 1),
    (.pair 3 1 6 18, 1),
    (.pair 3 1 8 16, 1),
    (.pair 3 1 10 14, 1),
    (.physical ⟨24, 1, 35⟩, 1)])

theorem cell4_ok : cellOK cell4 = true := by decide +kernel

theorem tree4_ok : treeOK cell4 [] tree4 = true := by decide +kernel

def cell5 : Cell := ⟨93 / 4000, 47 / 2000, 3, 37⟩

def tree5 : Tree :=
  (.leaf 2 [
    (.translate 17, 2),
    (.translate 20, 1),
    (.translate 26, 2),
    (.pair 2 1 0 14, 2),
    (.pair 3 1 3 33, 2),
    (.pair 3 1 6 30, 2),
    (.pair 3 1 9 27, 2),
    (.pair 3 1 12 23, 2),
    (.pair 3 1 17 18, 1),
    (.pair 3 1 21 21, 1),
    (.physical ⟨36, 1, 40⟩, 2)])

theorem cell5_ok : cellOK cell5 = true := by decide +kernel

theorem tree5_ok : treeOK cell5 [] tree5 = true := by decide +kernel

def cell6 : Cell := ⟨47 / 2000, 19 / 800, 3, 36⟩

def tree6 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 15, 2),
    (.pair 3 1 3 33, 2),
    (.pair 3 1 6 30, 2),
    (.pair 3 1 9 27, 2),
    (.pair 3 1 12 24, 2),
    (.pair 3 1 18 18, 1),
    (.pair 3 1 21 21, 1)])

theorem cell6_ok : cellOK cell6 = true := by decide +kernel

theorem tree6_ok : treeOK cell6 [] tree6 = true := by decide +kernel

def cell7 : Cell := ⟨19 / 800, 3 / 125, 5, 60⟩

def tree7 : Tree :=
  (.split ⟨36, 3, 8⟩
    (.split ⟨35, 1, 7⟩
      (.leaf 2 [
        (.translate 29, 2),
        (.translate 34, 1),
        (.pair 2 1 0 24, 2),
        (.pair 3 1 5 55, 2),
        (.pair 3 1 10 50, 2),
        (.pair 3 1 15 45, 2),
        (.pair 3 1 20 40, 2),
        (.pair 3 1 29 30, 1),
        (.infinite ⟨35, 1, 7⟩, 2)])
      (.leaf 2 [
        (.translate 34, 1),
        (.pair 2 1 0 25, 2),
        (.pair 3 1 5 52, 2),
        (.pair 3 1 10 47, 2),
        (.pair 3 1 15 42, 2),
        (.pair 3 1 20 37, 2),
        (.pair 3 1 29 30, 1),
        (.physical ⟨57, 1, 30⟩, 2),
        (.finite ⟨35, 1, 7⟩ 35, 2),
        (.finite ⟨35, 1, 7⟩ 36, 2)]))
    (.split ⟨34, 1, 7⟩
      (.leaf 2 [
        (.translate 34, 1),
        (.translate 39, 2),
        (.pair 2 1 0 25, 2),
        (.pair 3 1 5 55, 2),
        (.pair 3 1 10 50, 2),
        (.pair 3 1 15 45, 2),
        (.pair 3 1 20 40, 2),
        (.pair 3 1 29 30, 1),
        (.infinite ⟨34, 1, 7⟩, 2)])
      (.leaf 2 [
        (.translate 34, 1),
        (.pair 2 1 0 25, 2),
        (.pair 3 1 5 52, 2),
        (.pair 3 1 10 47, 2),
        (.pair 3 1 15 42, 2),
        (.pair 3 1 20 37, 2),
        (.pair 3 1 29 30, 1),
        (.physical ⟨57, 1, 30⟩, 2),
        (.finite ⟨36, 3, 8⟩ 36, 2),
        (.finite ⟨34, 1, 7⟩ 35, 2)])))

theorem cell7_ok : cellOK cell7 = true := by decide +kernel

theorem tree7_ok : treeOK cell7 [] tree7 = true := by decide +kernel

def cell8 : Cell := ⟨3 / 125, 97 / 4000, 5, 59⟩

def tree8 : Tree :=
  (.leaf 2 [
    (.width 0, 1),
    (.pair 3 1 0 56, 1),
    (.pair 3 1 1 55, 1),
    (.pair 3 1 5 51, 1),
    (.pair 3 1 6 50, 1),
    (.pair 3 1 10 46, 1),
    (.pair 3 1 11 45, 1),
    (.pair 3 1 15 41, 1),
    (.pair 3 1 16 40, 1),
    (.pair 3 1 20 36, 1),
    (.pair 3 1 21 35, 1),
    (.pair 3 1 25 31, 1),
    (.pair 3 1 26 30, 1)])

theorem cell8_ok : cellOK cell8 = true := by decide +kernel

theorem tree8_ok : treeOK cell8 [] tree8 = true := by decide +kernel

def cell9 : Cell := ⟨97 / 4000, 49 / 2000, 3, 35⟩

def tree9 : Tree :=
  (.split ⟨21, 4, 8⟩
    (.leaf 4 [
      (.pair 2 1 0 12, 4),
      (.pair 2 1 3 9, 4),
      (.pair 2 1 6 6, 1),
      (.pair 3 1 6 30, 2),
      (.pair 3 1 15 21, 2),
      (.pair 3 1 15 24, 2),
      (.pair 3 1 18 18, 2),
      (.pure ⟨27, 1, 11⟩, 2),
      (.physical ⟨33, 1, 27⟩, 4),
      (.infinite ⟨21, 4, 8⟩, 2)])
    (.leaf 2 [
      (.pair 2 1 0 15, 2),
      (.pair 3 1 3 31, 2),
      (.pair 3 1 6 28, 2),
      (.pair 3 1 9 25, 2),
      (.pair 3 1 12 22, 2),
      (.pair 3 1 18 18, 1),
      (.physical ⟨34, 1, 34⟩, 2),
      (.finite ⟨21, 4, 8⟩ 21, 2)]))

theorem cell9_ok : cellOK cell9 = true := by decide +kernel

theorem tree9_ok : treeOK cell9 [] tree9 = true := by decide +kernel

def cell10 : Cell := ⟨49 / 2000, 99 / 4000, 3, 35⟩

def tree10 : Tree :=
  (.leaf 1 [
    (.pair 3 1 0 33, 1),
    (.pair 3 1 3 30, 1),
    (.pair 3 1 6 27, 1),
    (.pair 3 1 9 24, 1),
    (.pair 3 1 12 21, 1),
    (.pair 3 1 15 18, 1)])

theorem cell10_ok : cellOK cell10 = true := by decide +kernel

theorem tree10_ok : treeOK cell10 [] tree10 = true := by decide +kernel

def cell11 : Cell := ⟨99 / 4000, 1 / 40, 3, 34⟩

def tree11 : Tree :=
  (.leaf 1 [
    (.pair 3 1 0 33, 1),
    (.pair 3 1 3 30, 1),
    (.pair 3 1 6 27, 1),
    (.pair 3 1 9 24, 1),
    (.pair 3 1 12 21, 1),
    (.pair 3 1 15 18, 1)])

theorem cell11_ok : cellOK cell11 = true := by decide +kernel

theorem tree11_ok : treeOK cell11 [] tree11 = true := by decide +kernel

def cell12 : Cell := ⟨1 / 40, 101 / 4000, 3, 34⟩

def tree12 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 15, 2),
    (.pair 3 1 3 30, 2),
    (.pair 3 1 6 27, 2),
    (.pair 3 1 9 24, 2),
    (.pair 3 1 12 21, 2),
    (.pair 3 1 18 18, 1),
    (.physical ⟨33, 1, 34⟩, 2)])

theorem cell12_ok : cellOK cell12 = true := by decide +kernel

theorem tree12_ok : treeOK cell12 [] tree12 = true := by decide +kernel

def cell13 : Cell := ⟨101 / 4000, 51 / 2000, 3, 34⟩

def tree13 : Tree :=
  (.leaf 1 [
    (.pair 2 1 0 12, 1),
    (.pair 3 1 3 30, 1),
    (.pair 3 1 6 27, 1),
    (.pair 3 1 9 24, 1),
    (.pair 3 1 15 18, 1),
    (.pure ⟨21, 1, 8⟩, 1),
    (.physical ⟨33, 1, 38⟩, 1)])

theorem cell13_ok : cellOK cell13 = true := by decide +kernel

theorem tree13_ok : treeOK cell13 [] tree13 = true := by decide +kernel

def cell14 : Cell := ⟨51 / 2000, 103 / 4000, 3, 33⟩

def tree14 : Tree :=
  (.leaf 1 [
    (.pair 2 1 0 12, 1),
    (.pair 3 1 3 30, 1),
    (.pair 3 1 6 27, 1),
    (.pair 3 1 9 24, 1),
    (.pair 3 1 15 18, 1),
    (.pure ⟨21, 1, 8⟩, 1)])

theorem cell14_ok : cellOK cell14 = true := by decide +kernel

theorem tree14_ok : treeOK cell14 [] tree14 = true := by decide +kernel

def cell15 : Cell := ⟨103 / 4000, 13 / 500, 2, 22⟩

def tree15 : Tree :=
  (.leaf 1 [
    (.pair 2 1 0 8, 1),
    (.pair 3 1 2 20, 1),
    (.pair 3 1 4 18, 1),
    (.pair 3 1 6 16, 1),
    (.pair 3 1 10 12, 1),
    (.pure ⟨14, 1, 8⟩, 1)])

theorem cell15_ok : cellOK cell15 = true := by decide +kernel

theorem tree15_ok : treeOK cell15 [] tree15 = true := by decide +kernel

def cell16 : Cell := ⟨13 / 500, 21 / 800, 2, 22⟩

def tree16 : Tree :=
  (.split ⟨14, 4, 9⟩
    (.leaf 2 [
      (.pair 2 1 0 8, 2),
      (.pair 2 1 2 6, 2),
      (.pair 2 1 4 4, 1),
      (.pair 3 1 10 12, 2),
      (.infinite ⟨14, 4, 9⟩, 2)])
    (.leaf 1 [
      (.pair 2 1 0 8, 1),
      (.pair 3 1 2 19, 1),
      (.pair 3 1 4 17, 1),
      (.pair 3 1 6 15, 1),
      (.pair 3 1 10 12, 1),
      (.finite ⟨14, 4, 9⟩ 14, 1),
      (.finiteShort ⟨14, 4, 9⟩ 21, 1)]))

theorem cell16_ok : cellOK cell16 = true := by decide +kernel

theorem tree16_ok : treeOK cell16 [] tree16 = true := by decide +kernel

def cell17 : Cell := ⟨21 / 800, 53 / 2000, 2, 22⟩

def tree17 : Tree :=
  (.split ⟨13, 3, 8⟩
    (.leaf 2 [
      (.translate 15, 2),
      (.translate 17, 2),
      (.translate 19, 2),
      (.pair 2 1 0 8, 2),
      (.pair 2 1 2 6, 2),
      (.pair 2 1 4 4, 1),
      (.pair 3 1 10 12, 2),
      (.physical ⟨20, 1, 24⟩, 2),
      (.infinite ⟨13, 3, 8⟩, 2)])
    (.leaf 1 [
      (.pair 2 1 0 8, 1),
      (.pair 3 1 2 19, 1),
      (.pair 3 1 4 17, 1),
      (.pair 3 1 6 15, 1),
      (.pair 3 1 10 12, 1),
      (.finite ⟨13, 3, 8⟩ 14, 1),
      (.finiteShort ⟨13, 3, 8⟩ 21, 1)]))

theorem cell17_ok : cellOK cell17 = true := by decide +kernel

theorem tree17_ok : treeOK cell17 [] tree17 = true := by decide +kernel

def cell18 : Cell := ⟨53 / 2000, 107 / 4000, 2, 21⟩

def tree18 : Tree :=
  (.split ⟨14, 3, 9⟩
    (.leaf 2 [
      (.pair 2 1 0 8, 2),
      (.pair 2 1 2 6, 2),
      (.pair 2 1 4 4, 1),
      (.pair 3 1 10 12, 2),
      (.physical ⟨20, 1, 25⟩, 2),
      (.infinite ⟨14, 3, 9⟩, 2)])
    (.leaf 1 [
      (.pair 2 1 0 8, 1),
      (.pair 3 1 2 19, 1),
      (.pair 3 1 4 17, 1),
      (.pair 3 1 6 15, 1),
      (.pair 3 1 10 12, 1),
      (.finite ⟨14, 3, 9⟩ 14, 1)]))

theorem cell18_ok : cellOK cell18 = true := by decide +kernel

theorem tree18_ok : treeOK cell18 [] tree18 = true := by decide +kernel

def cell19 : Cell := ⟨107 / 4000, 27 / 1000, 2, 21⟩

def tree19 : Tree :=
  (.leaf 2 [
    (.pair 3 1 0 20, 2),
    (.pair 3 1 2 18, 2),
    (.pair 3 1 4 16, 2),
    (.pair 3 1 6 14, 2),
    (.pair 3 1 8 12, 2),
    (.pair 3 1 10 10, 1)])

theorem cell19_ok : cellOK cell19 = true := by decide +kernel

theorem tree19_ok : treeOK cell19 [] tree19 = true := by decide +kernel

def cell20 : Cell := ⟨27 / 1000, 109 / 4000, 2, 21⟩

def tree20 : Tree :=
  (.leaf 1 [
    (.pair 2 1 0 10, 1),
    (.pair 3 1 2 18, 1),
    (.pair 3 1 4 16, 1),
    (.pair 3 1 6 14, 1),
    (.pair 3 1 8 12, 1),
    (.physical ⟨20, 1, 29⟩, 1)])

theorem cell20_ok : cellOK cell20 = true := by decide +kernel

theorem tree20_ok : treeOK cell20 [] tree20 = true := by decide +kernel

def cell21 : Cell := ⟨109 / 4000, 11 / 400, 2, 21⟩

def tree21 : Tree :=
  (.leaf 1 [
    (.pair 2 1 0 10, 1),
    (.pair 3 1 2 18, 1),
    (.pair 3 1 4 16, 1),
    (.pair 3 1 6 14, 1),
    (.pair 3 1 8 12, 1),
    (.physical ⟨20, 1, 32⟩, 1)])

theorem cell21_ok : cellOK cell21 = true := by decide +kernel

theorem tree21_ok : treeOK cell21 [] tree21 = true := by decide +kernel

def cell22 : Cell := ⟨11 / 400, 111 / 4000, 2, 21⟩

def tree22 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 8, 2),
    (.pair 3 1 2 18, 2),
    (.pair 3 1 4 16, 2),
    (.pair 3 1 6 14, 2),
    (.pair 3 1 10 10, 1),
    (.pair 3 1 12 12, 1),
    (.physical ⟨20, 1, 34⟩, 2)])

theorem cell22_ok : cellOK cell22 = true := by decide +kernel

theorem tree22_ok : treeOK cell22 [] tree22 = true := by decide +kernel

def cell23 : Cell := ⟨111 / 4000, 7 / 250, 2, 20⟩

def tree23 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 8, 2),
    (.pair 3 1 2 18, 2),
    (.pair 3 1 4 16, 2),
    (.pair 3 1 6 14, 2),
    (.pair 3 1 10 10, 1),
    (.pair 3 1 12 12, 1)])

theorem cell23_ok : cellOK cell23 = true := by decide +kernel

theorem tree23_ok : treeOK cell23 [] tree23 = true := by decide +kernel

def cell24 : Cell := ⟨7 / 250, 113 / 4000, 2, 20⟩

def tree24 : Tree :=
  (.split ⟨12, 4, 8⟩
    (.leaf 2 [
      (.pair 2 1 0 8, 1),
      (.pair 3 1 10 10, 1),
      (.pair 2 2 0 6, 1),
      (.pair 2 2 2 4, 1),
      (.infinite ⟨12, 4, 8⟩, 2)])
    (.leaf 2 [
      (.pair 2 1 0 8, 2),
      (.pair 3 1 2 18, 2),
      (.pair 3 1 4 16, 2),
      (.pair 3 1 6 14, 2),
      (.pair 3 1 10 10, 1),
      (.finite ⟨12, 4, 8⟩ 12, 2),
      (.finite ⟨12, 4, 8⟩ 13, 2)]))

theorem cell24_ok : cellOK cell24 = true := by decide +kernel

theorem tree24_ok : treeOK cell24 [] tree24 = true := by decide +kernel

def cell25 : Cell := ⟨113 / 4000, 57 / 2000, 2, 20⟩

def tree25 : Tree :=
  (.split ⟨12, 3, 8⟩
    (.leaf 2 [
      (.pair 2 1 0 8, 2),
      (.pair 2 1 2 6, 2),
      (.pair 2 1 4 4, 1),
      (.pair 3 1 10 10, 1),
      (.physical ⟨18, 2, 21⟩, 2),
      (.infinite ⟨12, 3, 8⟩, 2)])
    (.leaf 2 [
      (.pair 2 1 0 8, 2),
      (.pair 3 1 2 17, 2),
      (.pair 3 1 4 15, 2),
      (.pair 3 1 6 13, 2),
      (.pair 3 1 10 10, 1),
      (.physical ⟨19, 1, 28⟩, 2),
      (.finite ⟨12, 3, 8⟩ 12, 2)]))

theorem cell25_ok : cellOK cell25 = true := by decide +kernel

theorem tree25_ok : treeOK cell25 [] tree25 = true := by decide +kernel

def cell26 : Cell := ⟨57 / 2000, 29 / 1000, 2, 20⟩

def tree26 : Tree :=
  (.split ⟨12, 3, 8⟩
    (.split ⟨15, 2, 11⟩
      (.split ⟨14, 2, 10⟩
        (.split ⟨12, 1, 7⟩
          (.leaf 2 [
            (.pair 2 1 0 8, 1),
            (.pair 3 1 10 10, 1),
            (.pair 2 2 0 6, 1),
            (.pair 2 2 2 4, 1),
            (.physical ⟨18, 1, 21⟩, 2),
            (.infinite ⟨14, 2, 10⟩, 2),
            (.infinite ⟨12, 1, 7⟩, 2)])
          (.leaf 165088 [
            (.translate 11, 82544),
            (.short 19, 29285),
            (.pair 2 1 0 8, 165088),
            (.pair 3 1 2 18, 82544),
            (.pair 3 1 6 13, 82544),
            (.pair 3 1 9 10, 82544),
            (.pair 2 2 2 4, 82544),
            (.physical ⟨19, 1, 30⟩, 53259),
            (.infinite ⟨12, 3, 8⟩, 82544),
            (.infinite ⟨15, 2, 11⟩, 82544),
            (.finite ⟨12, 1, 7⟩ 12, 82544)]))
        (.leaf 237314 [
          (.short 19, 41931),
          (.pair 2 1 0 8, 237314),
          (.pair 2 1 2 6, 118657),
          (.pair 3 1 10 10, 118657),
          (.pair 3 1 12 12, 118657),
          (.pair 2 2 2 4, 118657),
          (.infinite ⟨15, 2, 11⟩, 237314),
          (.finite ⟨14, 2, 10⟩ 14, 237314),
          (.finiteShort ⟨14, 2, 10⟩ 19, 195383)]))
      (.split ⟨12, 1, 7⟩
        (.leaf 78792 [
          (.short 19, 13889),
          (.pair 2 1 0 8, 78792),
          (.pair 3 1 2 17, 78792),
          (.pair 2 1 4 4, 39396),
          (.pair 3 1 6 14, 78792),
          (.pair 3 1 10 10, 39396),
          (.finite ⟨15, 2, 11⟩ 16, 78792),
          (.finiteShort ⟨15, 2, 11⟩ 19, 64903),
          (.infinite ⟨12, 1, 7⟩, 78792)])
        (.leaf 22512 [
          (.short 19, 3961),
          (.pair 2 1 0 8, 22512),
          (.pair 3 1 2 17, 22512),
          (.pair 3 1 4 15, 22512),
          (.pair 3 1 6 13, 22512),
          (.pair 3 1 10 10, 11256),
          (.finiteShort ⟨15, 2, 11⟩ 19, 18551),
          (.finite ⟨12, 1, 7⟩ 12, 22512)])))
    (.leaf 53466 [
      (.short 19, 9332),
      (.pair 2 1 0 8, 53466),
      (.pair 3 1 2 17, 53466),
      (.pair 3 1 4 15, 53466),
      (.pair 3 1 6 13, 53466),
      (.pair 3 1 10 10, 26733),
      (.finite ⟨12, 3, 8⟩ 12, 53466),
      (.finiteShort ⟨12, 3, 8⟩ 19, 44134)]))

theorem cell26_ok : cellOK cell26 = true := by decide +kernel

theorem tree26_ok : treeOK cell26 [] tree26 = true := by decide +kernel

def cell27 : Cell := ⟨29 / 1000, 59 / 2000, 2, 20⟩

def tree27 : Tree :=
  (.split ⟨12, 2, 8⟩
    (.leaf 2 [
      (.pair 3 1 4 16, 2),
      (.pair 3 1 10 10, 1),
      (.pair 2 2 0 6, 2),
      (.physical ⟨18, 1, 23⟩, 2),
      (.infinite ⟨12, 2, 8⟩, 2)])
    (.leaf 2 [
      (.pair 2 1 0 8, 2),
      (.pair 3 1 2 17, 2),
      (.pair 3 1 4 15, 2),
      (.pair 3 1 6 13, 2),
      (.pair 3 1 10 10, 1),
      (.finite ⟨12, 2, 8⟩ 12, 2),
      (.finiteShort ⟨12, 2, 8⟩ 19, 2)]))

theorem cell27_ok : cellOK cell27 = true := by decide +kernel

theorem tree27_ok : treeOK cell27 [] tree27 = true := by decide +kernel

def cell28 : Cell := ⟨59 / 2000, 3 / 100, 3, 28⟩

def tree28 : Tree :=
  (.split ⟨21, 2, 10⟩
    (.split ⟨18, 1, 8⟩
      (.leaf 2 [
        (.pair 2 1 0 12, 1),
        (.pair 3 1 15 15, 1),
        (.pair 2 2 0 9, 1),
        (.pair 2 2 3 6, 1),
        (.physical ⟨27, 1, 26⟩, 2),
        (.infinite ⟨21, 2, 10⟩, 2),
        (.infinite ⟨18, 1, 8⟩, 2)])
      (.leaf 2 [
        (.pair 2 1 0 12, 2),
        (.pair 3 1 3 25, 2),
        (.pair 3 1 6 22, 2),
        (.pair 3 1 9 19, 2),
        (.pair 3 1 15 15, 1),
        (.finite ⟨18, 1, 8⟩ 18, 2)]))
    (.split ⟨18, 1, 8⟩
      (.leaf 2 [
        (.pair 2 1 0 12, 2),
        (.pair 2 1 3 9, 1),
        (.pair 3 1 3 25, 1),
        (.pair 3 1 6 22, 1),
        (.pair 3 1 6 24, 1),
        (.pair 3 1 9 21, 1),
        (.pair 3 1 15 15, 1),
        (.physical ⟨27, 1, 26⟩, 1),
        (.finite ⟨21, 2, 10⟩ 21, 1),
        (.infinite ⟨18, 1, 8⟩, 2)])
      (.leaf 2 [
        (.pair 2 1 0 12, 2),
        (.pair 3 1 3 25, 2),
        (.pair 3 1 6 22, 2),
        (.pair 3 1 9 19, 2),
        (.pair 3 1 15 15, 1),
        (.finite ⟨18, 1, 8⟩ 18, 2)])))

theorem cell28_ok : cellOK cell28 = true := by decide +kernel

theorem tree28_ok : treeOK cell28 [] tree28 = true := by decide +kernel

def cell29 : Cell := ⟨3 / 100, 61 / 2000, 2, 19⟩

def tree29 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 8, 1),
    (.pair 2 1 0 10, 1),
    (.pair 3 1 2 16, 2),
    (.pair 3 1 4 14, 2),
    (.pair 3 1 6 12, 2),
    (.pair 3 1 8 10, 1),
    (.physical ⟨18, 1, 29⟩, 2)])

theorem cell29_ok : cellOK cell29 = true := by decide +kernel

theorem tree29_ok : treeOK cell29 [] tree29 = true := by decide +kernel

def cell30 : Cell := ⟨61 / 2000, 31 / 1000, 2, 18⟩

def tree30 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 8, 1),
    (.pair 2 1 0 10, 1),
    (.pair 3 1 2 16, 2),
    (.pair 3 1 4 14, 2),
    (.pair 3 1 6 12, 2),
    (.pair 3 1 8 10, 1)])

theorem cell30_ok : cellOK cell30 = true := by decide +kernel

theorem tree30_ok : treeOK cell30 [] tree30 = true := by decide +kernel

def cell31 : Cell := ⟨31 / 1000, 63 / 2000, 4, 36⟩

def tree31 : Tree :=
  (.split ⟨27, 2, 11⟩
    (.split ⟨22, 3, 8⟩
      (.split ⟨20, 2, 7⟩
        (.leaf 2 [
          (.translate 31, 2),
          (.translate 35, 2),
          (.pair 2 1 0 16, 2),
          (.pair 2 1 4 12, 1),
          (.pair 2 2 4 8, 1),
          (.infinite ⟨27, 2, 11⟩, 2),
          (.infinite ⟨20, 2, 7⟩, 2)])
        (.leaf 1 [
          (.pair 2 1 0 16, 1),
          (.pair 3 1 4 31, 1),
          (.pair 3 1 8 27, 1),
          (.pair 3 1 12 23, 1),
          (.finite ⟨20, 2, 7⟩ 20, 1),
          (.finite ⟨20, 2, 7⟩ 21, 1),
          (.finite ⟨20, 2, 7⟩ 22, 1),
          (.finiteShort ⟨20, 2, 7⟩ 35, 1)]))
      (.split ⟨21, 1, 7⟩
        (.split ⟨20, 2, 7⟩
          (.leaf 2 [
            (.translate 11, 1),
            (.translate 31, 2),
            (.translate 35, 2),
            (.pair 2 1 7 8, 1),
            (.pair 2 2 0 12, 2),
            (.infinite ⟨27, 2, 11⟩, 2),
            (.infinite ⟨20, 2, 7⟩, 2)])
          (.leaf 2 [
            (.pair 2 1 0 16, 1),
            (.pair 2 2 0 12, 1),
            (.pair 2 2 4 8, 1),
            (.infinite ⟨27, 2, 11⟩, 2),
            (.finite ⟨22, 3, 8⟩ 25, 2),
            (.finite ⟨22, 3, 8⟩ 26, 2),
            (.finiteShort ⟨22, 3, 8⟩ 35, 2),
            (.infinite ⟨21, 1, 7⟩, 2),
            (.finite ⟨20, 2, 7⟩ 20, 2)]))
        (.split ⟨20, 2, 7⟩
          (.leaf 2 [
            (.translate 31, 2),
            (.translate 35, 2),
            (.pair 2 1 0 16, 1),
            (.pair 2 2 0 12, 1),
            (.pair 2 2 4 8, 1),
            (.infinite ⟨27, 2, 11⟩, 2),
            (.infinite ⟨20, 2, 7⟩, 2)])
          (.leaf 1 [
            (.pair 2 1 0 16, 1),
            (.pair 3 1 4 31, 1),
            (.pair 3 1 8 27, 1),
            (.pair 3 1 12 23, 1),
            (.finite ⟨22, 3, 8⟩ 22, 1),
            (.finiteShort ⟨22, 3, 8⟩ 35, 1),
            (.finite ⟨20, 2, 7⟩ 21, 1),
            (.finite ⟨20, 2, 7⟩ 20, 1)]))))
    (.split ⟨22, 3, 8⟩
      (.split ⟨20, 2, 7⟩
        (.split ⟨21, 1, 7⟩
          (.split ⟨12, 2, 5⟩
            (.split ⟨26, 1, 10⟩
              (.leaf 2 [
                (.translate 30, 2),
                (.translate 31, 2),
                (.translate 35, 2),
                (.pair 2 1 0 16, 1),
                (.pair 2 1 0 20, 1),
                (.pair 3 1 4 31, 2),
                (.pair 2 1 8 8, 1),
                (.pair 3 1 12 24, 1),
                (.infinite ⟨20, 2, 7⟩, 1),
                (.infinite ⟨12, 2, 5⟩, 1),
                (.infinite ⟨26, 1, 10⟩, 2)])
              (.split ⟨25, 1, 9⟩
                (.split ⟨0, 1, 3⟩
                  (.leaf 2 [
                    (.pair 3 1 4 31, 2),
                    (.pair 2 1 8 8, 1),
                    (.finite ⟨27, 2, 11⟩ 28, 2),
                    (.finite ⟨27, 2, 11⟩ 29, 2),
                    (.finite ⟨27, 2, 11⟩ 30, 2),
                    (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                    (.infinite ⟨20, 2, 7⟩, 2),
                    (.infinite ⟨12, 2, 5⟩, 2),
                    (.infinite ⟨0, 1, 3⟩, 2)])
                  (.leaf 4 [
                    (.pair 2 1 0 13, 1),
                    (.pair 2 1 0 16, 1),
                    (.pair 2 1 0 17, 1),
                    (.pair 2 1 1 12, 1),
                    (.pair 2 1 4 9, 1),
                    (.pair 3 1 4 31, 2),
                    (.pair 2 1 5 8, 1),
                    (.pair 3 1 8 28, 2),
                    (.physical ⟨32, 1, 18⟩, 2),
                    (.finite ⟨27, 2, 11⟩ 28, 1),
                    (.finite ⟨27, 2, 11⟩ 29, 2),
                    (.finite ⟨27, 2, 11⟩ 30, 2),
                    (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                    (.infinite ⟨20, 2, 7⟩, 3),
                    (.infinite ⟨21, 1, 7⟩, 1),
                    (.infinite ⟨12, 2, 5⟩, 2),
                    (.infinite ⟨25, 1, 9⟩, 1),
                    (.finite ⟨0, 1, 3⟩ 0, 1)]))
                (.split ⟨0, 1, 3⟩
                  (.leaf 2 [
                    (.pair 3 1 4 31, 2),
                    (.pair 2 1 8 8, 1),
                    (.finite ⟨27, 2, 11⟩ 28, 2),
                    (.finite ⟨27, 2, 11⟩ 29, 2),
                    (.finite ⟨27, 2, 11⟩ 30, 2),
                    (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                    (.infinite ⟨20, 2, 7⟩, 2),
                    (.infinite ⟨12, 2, 5⟩, 2),
                    (.infinite ⟨0, 1, 3⟩, 2)])
                  (.leaf 8 [
                    (.pair 2 1 0 13, 2),
                    (.pair 2 1 0 16, 2),
                    (.pair 2 1 0 17, 2),
                    (.pair 2 1 1 12, 2),
                    (.pair 2 1 4 9, 1),
                    (.pair 3 1 4 31, 5),
                    (.pair 2 1 5 8, 2),
                    (.pair 3 1 8 27, 1),
                    (.pair 3 1 8 28, 3),
                    (.pair 3 1 9 26, 1),
                    (.physical ⟨32, 1, 18⟩, 3),
                    (.finite ⟨27, 2, 11⟩ 28, 3),
                    (.finite ⟨27, 2, 11⟩ 29, 3),
                    (.finite ⟨27, 2, 11⟩ 30, 4),
                    (.finiteShort ⟨27, 2, 11⟩ 35, 5),
                    (.infinite ⟨20, 2, 7⟩, 6),
                    (.infinite ⟨21, 1, 7⟩, 2),
                    (.infinite ⟨12, 2, 5⟩, 4),
                    (.finite ⟨26, 1, 10⟩ 26, 1),
                    (.finite ⟨25, 1, 9⟩ 25, 2),
                    (.finite ⟨0, 1, 3⟩ 0, 2)]))))
            (.leaf 2 [
              (.translate 25, 1),
              (.pair 2 1 0 13, 1),
              (.pair 2 1 0 14, 1),
              (.pair 3 1 4 31, 2),
              (.pair 2 1 8 8, 1),
              (.pair 3 1 17 18, 1),
              (.pure ⟨25, 1, 9⟩, 1),
              (.pure ⟨26, 1, 10⟩, 1),
              (.finite ⟨27, 2, 11⟩ 29, 1),
              (.finite ⟨27, 2, 11⟩ 30, 2),
              (.finiteShort ⟨27, 2, 11⟩ 35, 2),
              (.infinite ⟨21, 1, 7⟩, 2),
              (.finite ⟨12, 2, 5⟩ 12, 2),
              (.finite ⟨12, 2, 5⟩ 13, 1)]))
          (.split ⟨12, 2, 5⟩
            (.split ⟨0, 1, 3⟩
              (.leaf 2 [
                (.pair 3 1 4 31, 2),
                (.pair 2 1 8 8, 1),
                (.finite ⟨27, 2, 11⟩ 28, 2),
                (.finite ⟨27, 2, 11⟩ 29, 2),
                (.finite ⟨27, 2, 11⟩ 30, 2),
                (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                (.infinite ⟨20, 2, 7⟩, 2),
                (.infinite ⟨12, 2, 5⟩, 2),
                (.infinite ⟨0, 1, 3⟩, 2)])
              (.leaf 5 [
                (.translate 20, 1),
                (.pair 2 1 0 13, 1),
                (.pair 2 1 0 16, 3),
                (.pair 2 1 1 12, 1),
                (.pair 2 1 4 9, 1),
                (.pair 3 1 4 31, 3),
                (.pair 2 1 5 8, 1),
                (.pair 3 1 8 27, 1),
                (.pair 3 1 8 28, 2),
                (.pair 3 1 12 23, 1),
                (.physical ⟨32, 1, 18⟩, 2),
                (.finite ⟨27, 2, 11⟩ 28, 2),
                (.finite ⟨27, 2, 11⟩ 29, 2),
                (.finite ⟨27, 2, 11⟩ 30, 2),
                (.finiteShort ⟨27, 2, 11⟩ 35, 3),
                (.infinite ⟨20, 2, 7⟩, 4),
                (.finite ⟨21, 1, 7⟩ 21, 1),
                (.finite ⟨21, 1, 7⟩ 22, 1),
                (.infinite ⟨12, 2, 5⟩, 2),
                (.finite ⟨0, 1, 3⟩ 0, 1)]))
            (.leaf 4 [
              (.pair 2 1 0 13, 1),
              (.pair 2 1 0 14, 1),
              (.pair 2 1 0 16, 2),
              (.pair 3 1 4 31, 4),
              (.pair 2 1 8 8, 1),
              (.pair 3 1 8 27, 2),
              (.pair 3 1 12 23, 2),
              (.pair 3 1 17 18, 1),
              (.finite ⟨27, 2, 11⟩ 28, 2),
              (.finite ⟨27, 2, 11⟩ 29, 2),
              (.finite ⟨27, 2, 11⟩ 30, 2),
              (.finiteShort ⟨27, 2, 11⟩ 35, 4),
              (.infinite ⟨20, 2, 7⟩, 2),
              (.finite ⟨21, 1, 7⟩ 21, 1),
              (.finite ⟨21, 1, 7⟩ 22, 2),
              (.finite ⟨12, 2, 5⟩ 12, 2),
              (.finite ⟨12, 2, 5⟩ 13, 1)])))
        (.leaf 1 [
          (.pair 2 1 0 16, 1),
          (.pair 3 1 4 31, 1),
          (.pair 3 1 8 27, 1),
          (.pair 3 1 12 23, 1),
          (.finiteShort ⟨27, 2, 11⟩ 35, 1),
          (.finite ⟨20, 2, 7⟩ 20, 1),
          (.finite ⟨20, 2, 7⟩ 21, 1),
          (.finite ⟨20, 2, 7⟩ 22, 1)]))
      (.split ⟨21, 1, 7⟩
        (.split ⟨20, 2, 7⟩
          (.split ⟨12, 2, 5⟩
            (.split ⟨25, 1, 9⟩
              (.leaf 2 [
                (.pair 2 1 0 20, 2),
                (.pair 3 1 4 31, 2),
                (.pair 2 1 8 8, 1),
                (.finite ⟨27, 2, 11⟩ 29, 2),
                (.finite ⟨27, 2, 11⟩ 30, 2),
                (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                (.finite ⟨22, 3, 8⟩ 24, 2),
                (.infinite ⟨12, 2, 5⟩, 2),
                (.infinite ⟨25, 1, 9⟩, 2)])
              (.split ⟨0, 1, 3⟩
                (.leaf 2 [
                  (.pair 3 1 4 31, 2),
                  (.pair 2 1 8 8, 1),
                  (.finite ⟨27, 2, 11⟩ 28, 2),
                  (.finite ⟨27, 2, 11⟩ 29, 2),
                  (.finite ⟨27, 2, 11⟩ 30, 2),
                  (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                  (.infinite ⟨20, 2, 7⟩, 2),
                  (.infinite ⟨12, 2, 5⟩, 2),
                  (.infinite ⟨0, 1, 3⟩, 2)])
                (.leaf 8 [
                  (.translate 11, 1),
                  (.pair 2 1 0 13, 2),
                  (.pair 2 1 0 16, 2),
                  (.pair 2 1 0 17, 2),
                  (.pair 2 1 1 12, 2),
                  (.pair 3 1 4 31, 6),
                  (.pair 2 1 5 8, 2),
                  (.pair 2 1 7 8, 1),
                  (.pair 3 1 8 28, 2),
                  (.pair 3 1 9 26, 2),
                  (.physical ⟨32, 1, 18⟩, 2),
                  (.finite ⟨27, 2, 11⟩ 28, 4),
                  (.finite ⟨27, 2, 11⟩ 29, 4),
                  (.finite ⟨27, 2, 11⟩ 30, 6),
                  (.finiteShort ⟨27, 2, 11⟩ 35, 6),
                  (.infinite ⟨21, 1, 7⟩, 2),
                  (.infinite ⟨20, 2, 7⟩, 6),
                  (.infinite ⟨12, 2, 5⟩, 4),
                  (.finite ⟨25, 1, 9⟩ 25, 2),
                  (.finite ⟨0, 1, 3⟩ 0, 2)])))
            (.leaf 2 [
              (.translate 25, 1),
              (.pair 2 1 0 13, 2),
              (.pair 3 1 4 31, 2),
              (.pair 3 1 8 27, 2),
              (.pair 3 1 17 18, 1),
              (.finiteShort ⟨27, 2, 11⟩ 35, 2),
              (.finite ⟨22, 3, 8⟩ 25, 1),
              (.finite ⟨22, 3, 8⟩ 26, 2),
              (.infinite ⟨21, 1, 7⟩, 2),
              (.finite ⟨12, 2, 5⟩ 12, 2),
              (.finite ⟨12, 2, 5⟩ 17, 1)]))
          (.leaf 1 [
            (.pair 2 1 0 16, 1),
            (.pair 3 1 4 31, 1),
            (.pair 3 1 8 27, 1),
            (.pair 3 1 12 23, 1),
            (.finiteShort ⟨27, 2, 11⟩ 35, 1),
            (.finite ⟨22, 3, 8⟩ 22, 1),
            (.finite ⟨20, 2, 7⟩ 20, 1),
            (.finite ⟨20, 2, 7⟩ 21, 1)]))
        (.split ⟨20, 2, 7⟩
          (.split ⟨12, 2, 5⟩
            (.split ⟨0, 1, 3⟩
              (.leaf 2 [
                (.pair 3 1 4 31, 2),
                (.pair 2 1 8 8, 1),
                (.finite ⟨27, 2, 11⟩ 28, 2),
                (.finite ⟨27, 2, 11⟩ 29, 2),
                (.finite ⟨27, 2, 11⟩ 30, 2),
                (.finiteShort ⟨27, 2, 11⟩ 35, 2),
                (.infinite ⟨20, 2, 7⟩, 2),
                (.infinite ⟨12, 2, 5⟩, 2),
                (.infinite ⟨0, 1, 3⟩, 2)])
              (.leaf 5 [
                (.translate 20, 1),
                (.pair 2 1 0 13, 1),
                (.pair 2 1 0 16, 3),
                (.pair 2 1 1 12, 1),
                (.pair 2 1 4 9, 1),
                (.pair 3 1 4 31, 3),
                (.pair 2 1 5 8, 1),
                (.pair 3 1 8 27, 1),
                (.pair 3 1 8 28, 2),
                (.pair 3 1 12 23, 1),
                (.physical ⟨32, 1, 18⟩, 2),
                (.finite ⟨27, 2, 11⟩ 28, 2),
                (.finite ⟨27, 2, 11⟩ 29, 2),
                (.finite ⟨27, 2, 11⟩ 30, 2),
                (.finiteShort ⟨27, 2, 11⟩ 35, 3),
                (.finite ⟨22, 3, 8⟩ 22, 1),
                (.finite ⟨21, 1, 7⟩ 21, 1),
                (.infinite ⟨20, 2, 7⟩, 4),
                (.infinite ⟨12, 2, 5⟩, 2),
                (.finite ⟨0, 1, 3⟩ 0, 1)]))
            (.leaf 4 [
              (.pair 2 1 0 13, 1),
              (.pair 2 1 0 14, 1),
              (.pair 2 1 0 16, 2),
              (.pair 3 1 4 31, 4),
              (.pair 2 1 8 8, 1),
              (.pair 3 1 8 27, 2),
              (.pair 3 1 12 23, 2),
              (.pair 3 1 17 18, 1),
              (.finite ⟨27, 2, 11⟩ 28, 2),
              (.finite ⟨27, 2, 11⟩ 29, 2),
              (.finite ⟨27, 2, 11⟩ 30, 2),
              (.finiteShort ⟨27, 2, 11⟩ 35, 4),
              (.finite ⟨22, 3, 8⟩ 22, 2),
              (.finite ⟨21, 1, 7⟩ 21, 1),
              (.infinite ⟨20, 2, 7⟩, 2),
              (.finite ⟨12, 2, 5⟩ 12, 2),
              (.finite ⟨12, 2, 5⟩ 13, 1)]))
          (.leaf 1 [
            (.pair 2 1 0 16, 1),
            (.pair 3 1 4 31, 1),
            (.pair 3 1 8 27, 1),
            (.pair 3 1 12 23, 1),
            (.finiteShort ⟨27, 2, 11⟩ 35, 1),
            (.finite ⟨22, 3, 8⟩ 22, 1),
            (.finite ⟨20, 2, 7⟩ 21, 1),
            (.finite ⟨20, 2, 7⟩ 20, 1)])))))

theorem cell31_ok : cellOK cell31 = true := by decide +kernel

theorem tree31_ok : treeOK cell31 [] tree31 = true := by decide +kernel

def cell32 : Cell := ⟨63 / 2000, 4 / 125, 2, 18⟩

def tree32 : Tree :=
  (.split ⟨12, 2, 9⟩
    (.leaf 1 [
      (.pair 2 1 0 6, 1),
      (.pair 2 1 2 4, 1),
      (.pair 3 1 8 10, 1),
      (.physical ⟨16, 1, 19⟩, 1),
      (.infinite ⟨12, 2, 9⟩, 1)])
    (.leaf 36917 [
      (.short 17, 6387),
      (.pair 2 1 0 6, 36917),
      (.pair 3 1 2 15, 36917),
      (.pair 3 1 4 13, 36917),
      (.pair 3 1 8 10, 36917),
      (.finite ⟨12, 2, 9⟩ 12, 36917),
      (.finiteShort ⟨12, 2, 9⟩ 17, 30530)]))

theorem cell32_ok : cellOK cell32 = true := by decide +kernel

theorem tree32_ok : treeOK cell32 [] tree32 = true := by decide +kernel

def cell33 : Cell := ⟨4 / 125, 13 / 400, 2, 18⟩

def tree33 : Tree :=
  (.split ⟨12, 1, 9⟩
    (.leaf 1 [
      (.translate 14, 1),
      (.translate 15, 1),
      (.pair 2 1 0 6, 1),
      (.pair 2 1 2 4, 1),
      (.pair 3 1 8 10, 1),
      (.physical ⟨16, 1, 21⟩, 1),
      (.infinite ⟨12, 1, 9⟩, 2)])
    (.leaf 1 [
      (.pair 2 1 0 6, 1),
      (.pair 3 1 2 15, 1),
      (.pair 3 1 4 13, 1),
      (.pair 3 1 8 10, 1),
      (.finite ⟨12, 1, 9⟩ 12, 1),
      (.finiteShort ⟨12, 1, 9⟩ 17, 1)]))

theorem cell33_ok : cellOK cell33 = true := by decide +kernel

theorem tree33_ok : treeOK cell33 [] tree33 = true := by decide +kernel

def cell34 : Cell := ⟨13 / 400, 33 / 1000, 2, 17⟩

def tree34 : Tree :=
  (.split ⟨12, 1, 9⟩
    (.leaf 1 [
      (.translate 14, 1),
      (.translate 15, 1),
      (.pair 2 1 0 6, 1),
      (.pair 2 1 2 4, 1),
      (.pair 3 1 8 10, 1),
      (.physical ⟨16, 1, 23⟩, 1),
      (.infinite ⟨12, 1, 9⟩, 2)])
    (.leaf 1 [
      (.pair 2 1 0 6, 1),
      (.pair 3 1 2 15, 1),
      (.pair 3 1 4 13, 1),
      (.pair 3 1 8 10, 1),
      (.finite ⟨12, 1, 9⟩ 12, 1)]))

theorem cell34_ok : cellOK cell34 = true := by decide +kernel

theorem tree34_ok : treeOK cell34 [] tree34 = true := by decide +kernel

def cell35 : Cell := ⟨33 / 1000, 67 / 2000, 4, 33⟩

def tree35 : Tree :=
  (.split ⟨24, 2, 10⟩
    (.leaf 1 [
      (.pair 2 1 0 12, 1),
      (.pair 2 1 4 8, 1),
      (.pair 3 1 16 20, 1),
      (.physical ⟨32, 1, 25⟩, 1),
      (.infinite ⟨24, 2, 10⟩, 1)])
    (.leaf 1 [
      (.pair 2 1 0 12, 1),
      (.pair 3 1 4 29, 1),
      (.pair 3 1 8 25, 1),
      (.pair 3 1 16 20, 1),
      (.finite ⟨24, 2, 10⟩ 24, 1)]))

theorem cell35_ok : cellOK cell35 = true := by decide +kernel

theorem tree35_ok : treeOK cell35 [] tree35 = true := by decide +kernel

def cell36 : Cell := ⟨67 / 2000, 17 / 500, 2, 17⟩

def tree36 : Tree :=
  (.split ⟨13, 1, 11⟩
    (.split ⟨10, 3, 8⟩
      (.leaf 2 [
        (.pair 2 1 0 6, 2),
        (.pair 2 1 2 4, 2),
        (.pair 3 1 8 8, 1),
        (.physical ⟨16, 1, 28⟩, 2),
        (.infinite ⟨10, 3, 8⟩, 2)])
      (.leaf 2 [
        (.pair 2 1 0 6, 2),
        (.pair 3 1 2 14, 2),
        (.pair 3 1 4 12, 2),
        (.pair 3 1 8 8, 1),
        (.finite ⟨10, 3, 8⟩ 10, 2),
        (.finite ⟨10, 3, 8⟩ 11, 2),
        (.finiteShort ⟨10, 3, 8⟩ 16, 2)]))
    (.leaf 1 [
      (.pair 2 1 0 8, 1),
      (.pair 3 1 2 14, 1),
      (.pair 3 1 4 12, 1),
      (.pair 3 1 6 10, 1),
      (.finiteShort ⟨13, 1, 11⟩ 16, 1)]))

theorem cell36_ok : cellOK cell36 = true := by decide +kernel

theorem tree36_ok : treeOK cell36 [] tree36 = true := by decide +kernel

def cell37 : Cell := ⟨17 / 500, 69 / 2000, 2, 16⟩

def tree37 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 6, 2),
    (.pair 3 1 2 14, 2),
    (.pair 3 1 4 12, 2),
    (.pair 3 1 8 8, 1),
    (.pair 3 1 10 10, 1)])

theorem cell37_ok : cellOK cell37 = true := by decide +kernel

theorem tree37_ok : treeOK cell37 [] tree37 = true := by decide +kernel

def cell38 : Cell := ⟨69 / 2000, 7 / 200, 2, 16⟩

def tree38 : Tree :=
  (.split ⟨10, 2, 8⟩
    (.leaf 2 [
      (.pair 2 1 0 6, 2),
      (.pair 2 1 2 4, 2),
      (.pair 3 1 8 8, 1),
      (.physical ⟨14, 1, 16⟩, 2),
      (.infinite ⟨10, 2, 8⟩, 2)])
    (.leaf 2 [
      (.pair 2 1 0 6, 2),
      (.pair 3 1 2 14, 2),
      (.pair 3 1 4 12, 2),
      (.pair 3 1 8 8, 1),
      (.finite ⟨10, 2, 8⟩ 10, 2),
      (.finite ⟨10, 2, 8⟩ 11, 2)]))

theorem cell38_ok : cellOK cell38 = true := by decide +kernel

theorem tree38_ok : treeOK cell38 [] tree38 = true := by decide +kernel

def cell39 : Cell := ⟨7 / 200, 71 / 2000, 4, 31⟩

def tree39 : Tree :=
  (.split ⟨20, 2, 8⟩
    (.leaf 2 [
      (.pair 2 1 0 12, 2),
      (.pair 2 1 4 8, 2),
      (.pair 3 1 16 16, 1),
      (.physical ⟨28, 1, 17⟩, 2),
      (.infinite ⟨20, 2, 8⟩, 2)])
    (.leaf 2 [
      (.pair 2 1 0 12, 2),
      (.pair 3 1 4 27, 2),
      (.pair 3 1 8 23, 2),
      (.pair 3 1 16 16, 1),
      (.finite ⟨20, 2, 8⟩ 20, 2),
      (.finite ⟨20, 2, 8⟩ 21, 2),
      (.finite ⟨20, 2, 8⟩ 22, 2)]))

theorem cell39_ok : cellOK cell39 = true := by decide +kernel

theorem tree39_ok : treeOK cell39 [] tree39 = true := by decide +kernel

def cell40 : Cell := ⟨71 / 2000, 9 / 250, 2, 16⟩

def tree40 : Tree :=
  (.split ⟨12, 1, 11⟩
    (.leaf 2 [
      (.pair 2 1 0 6, 2),
      (.pair 2 1 2 4, 2),
      (.pair 3 1 8 8, 1),
      (.pure ⟨10, 1, 8⟩, 2),
      (.physical ⟨14, 1, 18⟩, 2),
      (.infinite ⟨12, 1, 11⟩, 2)])
    (.split ⟨10, 1, 8⟩
      (.leaf 2 [
        (.pair 2 1 0 6, 2),
        (.pair 2 1 2 4, 1),
        (.pair 3 1 2 13, 1),
        (.pair 3 1 4 12, 1),
        (.pair 3 1 8 8, 1),
        (.physical ⟨14, 1, 18⟩, 1),
        (.finite ⟨12, 1, 11⟩ 12, 1),
        (.finiteShort ⟨12, 1, 11⟩ 15, 1),
        (.infinite ⟨10, 1, 8⟩, 2)])
      (.leaf 2 [
        (.pair 2 1 0 6, 2),
        (.pair 3 1 2 13, 2),
        (.pair 3 1 4 11, 2),
        (.pair 3 1 8 8, 1),
        (.finiteShort ⟨12, 1, 11⟩ 15, 2),
        (.finite ⟨10, 1, 8⟩ 10, 2)])))

theorem cell40_ok : cellOK cell40 = true := by decide +kernel

theorem tree40_ok : treeOK cell40 [] tree40 = true := by decide +kernel

def cell41 : Cell := ⟨9 / 250, 37 / 1000, 3, 23⟩

def tree41 : Tree :=
  (.split ⟨15, 1, 8⟩
    (.split ⟨14, 1, 7⟩
      (.split ⟨18, 1, 11⟩
        (.leaf 2 [
          (.translate 13, 1),
          (.translate 14, 1),
          (.pair 2 1 0 9, 2),
          (.pair 2 1 3 6, 2),
          (.pair 3 1 10 12, 1),
          (.physical ⟨21, 1, 19⟩, 2),
          (.infinite ⟨15, 1, 8⟩, 2),
          (.infinite ⟨18, 1, 11⟩, 2)])
        (.leaf 2 [
          (.pair 2 1 0 9, 2),
          (.pair 2 1 3 6, 1),
          (.pair 3 1 3 19, 1),
          (.pair 3 1 6 18, 1),
          (.pair 3 1 12 12, 1),
          (.physical ⟨21, 1, 19⟩, 1),
          (.infinite ⟨15, 1, 8⟩, 2),
          (.finite ⟨18, 1, 11⟩ 18, 1),
          (.finiteShort ⟨18, 1, 11⟩ 22, 1)]))
      (.split ⟨18, 1, 11⟩
        (.leaf 2 [
          (.translate 11, 2),
          (.translate 14, 1),
          (.pair 2 1 0 8, 2),
          (.pair 2 1 3 6, 2),
          (.pair 3 1 11 12, 1),
          (.physical ⟨21, 1, 19⟩, 2),
          (.infinite ⟨15, 1, 8⟩, 2),
          (.infinite ⟨18, 1, 11⟩, 2)])
        (.leaf 2 [
          (.translate 8, 1),
          (.translate 14, 1),
          (.pair 2 1 0 9, 2),
          (.pair 2 1 3 6, 1),
          (.pair 3 1 3 19, 1),
          (.pair 3 1 5 18, 1),
          (.pair 3 1 11 12, 1),
          (.physical ⟨21, 1, 19⟩, 1),
          (.infinite ⟨15, 1, 8⟩, 2),
          (.finite ⟨18, 1, 11⟩ 18, 1),
          (.finiteShort ⟨18, 1, 11⟩ 22, 1)])))
    (.leaf 2 [
      (.pair 2 1 0 9, 2),
      (.pair 3 1 3 19, 2),
      (.pair 3 1 6 16, 2),
      (.pair 3 1 12 12, 1),
      (.finite ⟨15, 1, 8⟩ 15, 2),
      (.finiteShort ⟨15, 1, 8⟩ 22, 2)]))

theorem cell41_ok : cellOK cell41 = true := by decide +kernel

theorem tree41_ok : treeOK cell41 [] tree41 = true := by decide +kernel

def cell42 : Cell := ⟨37 / 1000, 3 / 80, 3, 22⟩

def tree42 : Tree :=
  (.split ⟨14, 2, 8⟩
    (.split ⟨18, 1, 12⟩
      (.split ⟨15, 1, 8⟩
        (.leaf 2 [
          (.translate 8, 2),
          (.translate 11, 2),
          (.translate 14, 1),
          (.pair 2 1 0 8, 2),
          (.pair 2 1 3 5, 2),
          (.pair 3 1 11 12, 1),
          (.physical ⟨21, 1, 22⟩, 2),
          (.infinite ⟨18, 1, 12⟩, 2),
          (.infinite ⟨15, 1, 8⟩, 2)])
        (.leaf 2 [
          (.translate 14, 1),
          (.pair 2 1 0 9, 2),
          (.pair 3 1 3 19, 2),
          (.pair 3 1 6 16, 2),
          (.pair 3 1 11 12, 1),
          (.finite ⟨15, 1, 8⟩ 15, 2)]))
      (.split ⟨8, 1, 5⟩
        (.split ⟨11, 1, 6⟩
          (.leaf 1 [
            (.translate 14, 1),
            (.translate 17, 1),
            (.translate 20, 1),
            (.pair 2 2 0 6, 1),
            (.infinite ⟨14, 2, 8⟩, 1),
            (.finiteShort ⟨18, 1, 12⟩ 21, 1),
            (.infinite ⟨11, 1, 6⟩, 1)])
          (.leaf 1 [
            (.pair 2 2 0 6, 1),
            (.physical ⟨20, 1, 17⟩, 1),
            (.infinite ⟨14, 2, 8⟩, 1),
            (.finite ⟨11, 1, 6⟩ 12, 1),
            (.finite ⟨11, 1, 6⟩ 13, 1)]))
        (.split ⟨15, 1, 8⟩
          (.leaf 2 [
            (.pair 2 1 0 9, 1),
            (.pair 3 1 3 19, 1),
            (.pair 3 1 6 18, 1),
            (.pair 3 1 12 12, 1),
            (.pair 2 2 0 6, 1),
            (.finite ⟨18, 1, 12⟩ 18, 1),
            (.finiteShort ⟨18, 1, 12⟩ 21, 1),
            (.infinite ⟨15, 1, 8⟩, 2)])
          (.leaf 2 [
            (.translate 14, 1),
            (.pair 2 1 0 9, 2),
            (.pair 3 1 3 19, 2),
            (.pair 3 1 6 16, 2),
            (.pair 3 1 11 12, 1),
            (.finite ⟨15, 1, 8⟩ 15, 2)]))))
    (.leaf 2 [
      (.translate 14, 1),
      (.pair 2 1 0 9, 2),
      (.pair 3 1 3 19, 2),
      (.pair 3 1 6 16, 2),
      (.pair 3 1 11 12, 1),
      (.finite ⟨14, 2, 8⟩ 15, 2)]))

theorem cell42_ok : cellOK cell42 = true := by decide +kernel

theorem tree42_ok : treeOK cell42 [] tree42 = true := by decide +kernel

def cell43 : Cell := ⟨3 / 80, 19 / 500, 4, 29⟩

def tree43 : Tree :=
  (.split ⟨20, 2, 9⟩
    (.split ⟨23, 1, 11⟩
      (.split ⟨22, 1, 10⟩
        (.split ⟨19, 1, 8⟩
          (.leaf 47168 [
            (.translate 23, 47168),
            (.translate 27, 47168),
            (.short 28, 8225),
            (.pair 3 1 16 16, 23584),
            (.pair 2 2 0 8, 47168),
            (.physical ⟨28, 1, 24⟩, 38943),
            (.infinite ⟨23, 1, 11⟩, 47168),
            (.infinite ⟨19, 1, 8⟩, 47168)])
          (.leaf 4824 [
            (.short 28, 845),
            (.pair 3 1 16 16, 2412),
            (.pair 2 2 0 8, 4824),
            (.infinite ⟨20, 2, 9⟩, 4824),
            (.finiteShort ⟨19, 1, 8⟩ 28, 3979)]))
        (.leaf 4824 [
          (.short 28, 845),
          (.pair 3 1 16 16, 2412),
          (.pair 2 2 0 8, 4824),
          (.infinite ⟨20, 2, 9⟩, 4824),
          (.finiteShort ⟨22, 1, 10⟩ 28, 3979)]))
      (.leaf 4824 [
        (.short 28, 845),
        (.pair 3 1 16 16, 2412),
        (.pair 2 2 0 8, 4824),
        (.infinite ⟨20, 2, 9⟩, 4824),
        (.finiteShort ⟨23, 1, 11⟩ 28, 3979)]))
    (.leaf 2 [
      (.pair 2 1 0 12, 2),
      (.pair 3 1 4 25, 2),
      (.pair 3 1 8 21, 2),
      (.pair 3 1 16 16, 1),
      (.finite ⟨20, 2, 9⟩ 20, 2)]))

theorem cell43_ok : cellOK cell43 = true := by decide +kernel

theorem tree43_ok : treeOK cell43 [] tree43 = true := by decide +kernel

def cell44 : Cell := ⟨19 / 500, 77 / 2000, 4, 29⟩

def tree44 : Tree :=
  (.leaf 2 [
    (.short 28, 2),
    (.pair 2 1 0 12, 2),
    (.pair 3 1 4 24, 2),
    (.pair 3 1 8 20, 2),
    (.pair 3 1 16 16, 1)])

theorem cell44_ok : cellOK cell44 = true := by decide +kernel

theorem tree44_ok : treeOK cell44 [] tree44 = true := by decide +kernel

def cell45 : Cell := ⟨77 / 2000, 39 / 1000, 4, 28⟩

def tree45 : Tree :=
  (.leaf 2 [
    (.pair 2 1 0 12, 2),
    (.pair 3 1 4 24, 2),
    (.pair 3 1 8 20, 2),
    (.pair 3 1 16 16, 1)])

theorem cell45_ok : cellOK cell45 = true := by decide +kernel

theorem tree45_ok : treeOK cell45 [] tree45 = true := by decide +kernel

def cell46 : Cell := ⟨39 / 1000, 79 / 2000, 4, 28⟩

def tree46 : Tree :=
  (.split ⟨22, 1, 11⟩
    (.split ⟨17, 1, 7⟩
      (.split ⟨21, 1, 10⟩
        (.split ⟨16, 2, 7⟩
          (.leaf 1 [
            (.translate 26, 1),
            (.translate 27, 1),
            (.pair 2 1 0 12, 1),
            (.pair 2 1 4 8, 1),
            (.infinite ⟨22, 1, 11⟩, 1),
            (.infinite ⟨16, 2, 7⟩, 1)])
          (.leaf 1 [
            (.pair 2 2 0 8, 1),
            (.physical ⟨25, 1, 17⟩, 1),
            (.infinite ⟨17, 1, 7⟩, 1),
            (.infinite ⟨21, 1, 10⟩, 1),
            (.finite ⟨16, 2, 7⟩ 16, 1)]))
        (.split ⟨16, 2, 7⟩
          (.leaf 1 [
            (.translate 26, 1),
            (.translate 27, 1),
            (.pair 2 2 0 8, 1),
            (.infinite ⟨22, 1, 11⟩, 1),
            (.infinite ⟨16, 2, 7⟩, 1)])
          (.leaf 1 [
            (.pair 2 2 0 8, 1),
            (.infinite ⟨22, 1, 11⟩, 1),
            (.infinite ⟨17, 1, 7⟩, 1),
            (.finite ⟨21, 1, 10⟩ 21, 1),
            (.finite ⟨21, 1, 10⟩ 26, 1),
            (.finiteShort ⟨21, 1, 10⟩ 27, 1),
            (.finite ⟨16, 2, 7⟩ 16, 1)])))
      (.split ⟨16, 2, 7⟩
        (.leaf 1 [
          (.translate 26, 1),
          (.translate 27, 1),
          (.pair 2 2 0 8, 1),
          (.infinite ⟨22, 1, 11⟩, 1),
          (.infinite ⟨16, 2, 7⟩, 1)])
        (.leaf 1 [
          (.translate 15, 1),
          (.pair 2 1 0 11, 1),
          (.pair 3 1 4 23, 1),
          (.pair 3 1 8 19, 1),
          (.finite ⟨16, 2, 7⟩ 17, 1),
          (.finite ⟨16, 2, 7⟩ 18, 1),
          (.finiteShort ⟨16, 2, 7⟩ 27, 1),
          (.finite ⟨16, 2, 7⟩ 16, 1)])))
    (.split ⟨17, 1, 7⟩
      (.split ⟨21, 1, 10⟩
        (.split ⟨16, 2, 7⟩
          (.split ⟨18, 1, 8⟩
            (.split ⟨14, 1, 6⟩
              (.split ⟨20, 1, 9⟩
                (.leaf 1 [
                  (.translate 18, 1),
                  (.translate 19, 1),
                  (.pair 2 2 0 8, 1),
                  (.physical ⟨24, 1, 14⟩, 1),
                  (.infinite ⟨14, 1, 6⟩, 1),
                  (.infinite ⟨20, 1, 9⟩, 1)])
                (.leaf 1 [
                  (.translate 18, 1),
                  (.translate 19, 1),
                  (.pair 2 1 0 12, 1),
                  (.pair 2 1 4 8, 1),
                  (.physical ⟨25, 1, 17⟩, 1),
                  (.infinite ⟨21, 1, 10⟩, 1),
                  (.infinite ⟨14, 1, 6⟩, 1),
                  (.finite ⟨20, 1, 9⟩ 20, 1)]))
              (.leaf 1 [
                (.translate 25, 1),
                (.pair 2 2 0 8, 1),
                (.finite ⟨22, 1, 11⟩ 26, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.infinite ⟨21, 1, 10⟩, 1),
                (.infinite ⟨18, 1, 8⟩, 1),
                (.finite ⟨14, 1, 6⟩ 16, 1),
                (.finite ⟨14, 1, 6⟩ 17, 1)]))
            (.split ⟨14, 1, 6⟩
              (.leaf 1 [
                (.translate 18, 1),
                (.translate 19, 1),
                (.pair 2 2 0 8, 1),
                (.physical ⟨25, 1, 17⟩, 1),
                (.infinite ⟨21, 1, 10⟩, 1),
                (.finite ⟨18, 1, 8⟩ 20, 1),
                (.infinite ⟨14, 1, 6⟩, 1)])
              (.leaf 1 [
                (.pair 2 1 0 12, 1),
                (.pair 3 1 4 23, 1),
                (.pair 3 1 8 19, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.finite ⟨18, 1, 8⟩ 18, 1),
                (.finite ⟨14, 1, 6⟩ 16, 1),
                (.finite ⟨14, 1, 6⟩ 17, 1)])))
          (.leaf 1 [
            (.pair 2 2 0 8, 1),
            (.physical ⟨25, 1, 17⟩, 1),
            (.infinite ⟨17, 1, 7⟩, 1),
            (.infinite ⟨21, 1, 10⟩, 1),
            (.finite ⟨16, 2, 7⟩ 16, 1)]))
        (.split ⟨16, 2, 7⟩
          (.split ⟨18, 1, 8⟩
            (.split ⟨14, 1, 6⟩
              (.split ⟨20, 1, 9⟩
                (.leaf 1 [
                  (.translate 18, 1),
                  (.translate 19, 1),
                  (.pair 2 1 0 12, 1),
                  (.pair 2 1 4 8, 1),
                  (.physical ⟨24, 1, 14⟩, 1),
                  (.infinite ⟨14, 1, 6⟩, 1),
                  (.infinite ⟨20, 1, 9⟩, 1)])
                (.leaf 2 [
                  (.translate 18, 2),
                  (.translate 19, 2),
                  (.pair 2 1 0 12, 2),
                  (.pair 2 1 4 8, 1),
                  (.pair 3 1 4 23, 1),
                  (.pair 3 1 8 20, 1),
                  (.physical ⟨24, 1, 14⟩, 1),
                  (.finite ⟨22, 1, 11⟩ 22, 1),
                  (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                  (.finite ⟨21, 1, 10⟩ 21, 1),
                  (.infinite ⟨14, 1, 6⟩, 2),
                  (.finite ⟨20, 1, 9⟩ 20, 1)]))
              (.leaf 1 [
                (.pair 2 1 0 12, 1),
                (.pair 3 1 4 23, 1),
                (.pair 3 1 8 19, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.finite ⟨14, 1, 6⟩ 16, 1),
                (.finite ⟨14, 1, 6⟩ 17, 1),
                (.finite ⟨14, 1, 6⟩ 18, 1)]))
            (.split ⟨14, 1, 6⟩
              (.leaf 2 [
                (.translate 11, 1),
                (.translate 18, 2),
                (.translate 19, 2),
                (.pair 2 1 0 12, 2),
                (.pair 2 1 4 7, 1),
                (.pair 3 1 4 23, 1),
                (.pair 3 1 8 20, 1),
                (.physical ⟨24, 1, 14⟩, 1),
                (.finite ⟨22, 1, 11⟩ 22, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.finite ⟨21, 1, 10⟩ 21, 1),
                (.finite ⟨18, 1, 8⟩ 20, 1),
                (.infinite ⟨14, 1, 6⟩, 2)])
              (.leaf 1 [
                (.pair 2 1 0 12, 1),
                (.pair 3 1 4 23, 1),
                (.pair 3 1 8 19, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.finite ⟨18, 1, 8⟩ 18, 1),
                (.finite ⟨14, 1, 6⟩ 16, 1),
                (.finite ⟨14, 1, 6⟩ 17, 1)])))
          (.leaf 1 [
            (.pair 2 1 0 12, 1),
            (.pair 3 1 4 23, 1),
            (.pair 3 1 8 19, 1),
            (.finiteShort ⟨22, 1, 11⟩ 27, 1),
            (.finite ⟨16, 2, 7⟩ 16, 1),
            (.finite ⟨16, 2, 7⟩ 17, 1),
            (.finite ⟨16, 2, 7⟩ 18, 1)])))
      (.split ⟨16, 2, 7⟩
        (.split ⟨15, 1, 6⟩
          (.split ⟨21, 1, 10⟩
            (.split ⟨14, 1, 6⟩
              (.split ⟨18, 1, 8⟩
                (.split ⟨20, 1, 9⟩
                  (.leaf 1 [
                    (.translate 19, 1),
                    (.pair 2 1 0 12, 1),
                    (.pair 2 1 4 8, 1),
                    (.physical ⟨24, 1, 14⟩, 1),
                    (.infinite ⟨15, 1, 6⟩, 1),
                    (.infinite ⟨20, 1, 9⟩, 1)])
                  (.leaf 1 [
                    (.translate 19, 1),
                    (.pair 2 1 0 12, 1),
                    (.pair 2 1 4 8, 1),
                    (.physical ⟨25, 1, 17⟩, 1),
                    (.infinite ⟨15, 1, 6⟩, 1),
                    (.infinite ⟨21, 1, 10⟩, 1),
                    (.finite ⟨20, 1, 9⟩ 20, 1)]))
                (.leaf 1 [
                  (.translate 19, 1),
                  (.pair 2 1 0 12, 1),
                  (.pair 2 1 4 8, 1),
                  (.physical ⟨25, 1, 17⟩, 1),
                  (.infinite ⟨15, 1, 6⟩, 1),
                  (.infinite ⟨21, 1, 10⟩, 1),
                  (.finite ⟨18, 1, 8⟩ 20, 1)]))
              (.leaf 1 [
                (.pair 2 1 0 12, 1),
                (.pair 3 1 4 23, 1),
                (.pair 3 1 8 19, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.finite ⟨14, 1, 6⟩ 17, 1),
                (.finite ⟨14, 1, 6⟩ 18, 1),
                (.finite ⟨14, 1, 6⟩ 16, 1)]))
            (.split ⟨14, 1, 6⟩
              (.split ⟨18, 1, 8⟩
                (.split ⟨20, 1, 9⟩
                  (.leaf 1 [
                    (.translate 19, 1),
                    (.pair 2 1 0 12, 1),
                    (.pair 2 1 4 8, 1),
                    (.physical ⟨24, 1, 14⟩, 1),
                    (.infinite ⟨15, 1, 6⟩, 1),
                    (.infinite ⟨20, 1, 9⟩, 1)])
                  (.leaf 2 [
                    (.translate 19, 2),
                    (.pair 2 1 0 12, 2),
                    (.pair 2 1 4 8, 1),
                    (.pair 3 1 4 23, 1),
                    (.pair 3 1 8 20, 1),
                    (.physical ⟨24, 1, 14⟩, 1),
                    (.finite ⟨22, 1, 11⟩ 22, 1),
                    (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                    (.infinite ⟨15, 1, 6⟩, 2),
                    (.finite ⟨21, 1, 10⟩ 21, 1),
                    (.finite ⟨20, 1, 9⟩ 20, 1)]))
                (.leaf 2 [
                  (.translate 19, 2),
                  (.translate 23, 1),
                  (.pair 2 1 0 12, 2),
                  (.pair 2 1 4 8, 1),
                  (.pair 3 1 4 23, 1),
                  (.pair 3 1 8 19, 1),
                  (.physical ⟨24, 1, 14⟩, 1),
                  (.finite ⟨22, 1, 11⟩ 22, 1),
                  (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                  (.infinite ⟨15, 1, 6⟩, 2),
                  (.finite ⟨21, 1, 10⟩ 21, 1),
                  (.finite ⟨18, 1, 8⟩ 20, 1)]))
              (.leaf 1 [
                (.translate 15, 1),
                (.pair 2 1 0 11, 1),
                (.pair 3 1 4 23, 1),
                (.pair 3 1 8 19, 1),
                (.finiteShort ⟨22, 1, 11⟩ 27, 1),
                (.finite ⟨14, 1, 6⟩ 17, 1),
                (.finite ⟨14, 1, 6⟩ 18, 1),
                (.finite ⟨14, 1, 6⟩ 16, 1)])))
          (.leaf 1 [
            (.pair 2 1 0 12, 1),
            (.pair 3 1 4 23, 1),
            (.pair 3 1 8 19, 1),
            (.finiteShort ⟨22, 1, 11⟩ 27, 1),
            (.finite ⟨15, 1, 6⟩ 17, 1),
            (.finite ⟨15, 1, 6⟩ 18, 1),
            (.finite ⟨15, 1, 6⟩ 16, 1)]))
        (.leaf 1 [
          (.pair 2 1 0 12, 1),
          (.pair 3 1 4 23, 1),
          (.pair 3 1 8 19, 1),
          (.finiteShort ⟨22, 1, 11⟩ 27, 1),
          (.finite ⟨16, 2, 7⟩ 17, 1),
          (.finite ⟨16, 2, 7⟩ 18, 1),
          (.finite ⟨16, 2, 7⟩ 16, 1)]))))

theorem cell46_ok : cellOK cell46 = true := by decide +kernel

theorem tree46_ok : treeOK cell46 [] tree46 = true := by decide +kernel

def cell47 : Cell := ⟨79 / 2000, 1 / 25, 4, 27⟩

def tree47 : Tree :=
  (.split ⟨16, 1, 7⟩
    (.leaf 1 [
      (.pair 2 1 0 12, 1),
      (.pair 3 1 4 24, 1),
      (.pair 3 1 8 20, 1),
      (.infinite ⟨16, 1, 7⟩, 1)])
    (.leaf 1 [
      (.pair 2 1 0 12, 1),
      (.pair 3 1 4 23, 1),
      (.pair 3 1 8 19, 1),
      (.finite ⟨16, 1, 7⟩ 16, 1),
      (.finite ⟨16, 1, 7⟩ 17, 1),
      (.finite ⟨16, 1, 7⟩ 18, 1)]))

theorem cell47_ok : cellOK cell47 = true := by decide +kernel

theorem tree47_ok : treeOK cell47 [] tree47 = true := by decide +kernel

/-- The closed cells in increasing order, with their associated trees. -/
def records : List (Cell × Tree) := [
  (cell0, tree0),
  (cell1, tree1),
  (cell2, tree2),
  (cell3, tree3),
  (cell4, tree4),
  (cell5, tree5),
  (cell6, tree6),
  (cell7, tree7),
  (cell8, tree8),
  (cell9, tree9),
  (cell10, tree10),
  (cell11, tree11),
  (cell12, tree12),
  (cell13, tree13),
  (cell14, tree14),
  (cell15, tree15),
  (cell16, tree16),
  (cell17, tree17),
  (cell18, tree18),
  (cell19, tree19),
  (cell20, tree20),
  (cell21, tree21),
  (cell22, tree22),
  (cell23, tree23),
  (cell24, tree24),
  (cell25, tree25),
  (cell26, tree26),
  (cell27, tree27),
  (cell28, tree28),
  (cell29, tree29),
  (cell30, tree30),
  (cell31, tree31),
  (cell32, tree32),
  (cell33, tree33),
  (cell34, tree34),
  (cell35, tree35),
  (cell36, tree36),
  (cell37, tree37),
  (cell38, tree38),
  (cell39, tree39),
  (cell40, tree40),
  (cell41, tree41),
  (cell42, tree42),
  (cell43, tree43),
  (cell44, tree44),
  (cell45, tree45),
  (cell46, tree46),
  (cell47, tree47)
]

theorem records_ok :
    records.all (fun r => cellOK r.1 && treeOK r.1 [] r.2) = true := by
  simp only [records, List.all_nil, List.all_cons,
    cell0_ok, tree0_ok,
    cell1_ok, tree1_ok,
    cell2_ok, tree2_ok,
    cell3_ok, tree3_ok,
    cell4_ok, tree4_ok,
    cell5_ok, tree5_ok,
    cell6_ok, tree6_ok,
    cell7_ok, tree7_ok,
    cell8_ok, tree8_ok,
    cell9_ok, tree9_ok,
    cell10_ok, tree10_ok,
    cell11_ok, tree11_ok,
    cell12_ok, tree12_ok,
    cell13_ok, tree13_ok,
    cell14_ok, tree14_ok,
    cell15_ok, tree15_ok,
    cell16_ok, tree16_ok,
    cell17_ok, tree17_ok,
    cell18_ok, tree18_ok,
    cell19_ok, tree19_ok,
    cell20_ok, tree20_ok,
    cell21_ok, tree21_ok,
    cell22_ok, tree22_ok,
    cell23_ok, tree23_ok,
    cell24_ok, tree24_ok,
    cell25_ok, tree25_ok,
    cell26_ok, tree26_ok,
    cell27_ok, tree27_ok,
    cell28_ok, tree28_ok,
    cell29_ok, tree29_ok,
    cell30_ok, tree30_ok,
    cell31_ok, tree31_ok,
    cell32_ok, tree32_ok,
    cell33_ok, tree33_ok,
    cell34_ok, tree34_ok,
    cell35_ok, tree35_ok,
    cell36_ok, tree36_ok,
    cell37_ok, tree37_ok,
    cell38_ok, tree38_ok,
    cell39_ok, tree39_ok,
    cell40_ok, tree40_ok,
    cell41_ok, tree41_ok,
    cell42_ok, tree42_ok,
    cell43_ok, tree43_ok,
    cell44_ok, tree44_ok,
    cell45_ok, tree45_ok,
    cell46_ok, tree46_ok,
    cell47_ok, tree47_ok,
    Bool.and_self]

theorem records_chain : chainOK (1 / 25) (11 / 500) (records.map Prod.fst) = true := by
  decide +kernel

end Erdos361.Certificates.Row3Lower
