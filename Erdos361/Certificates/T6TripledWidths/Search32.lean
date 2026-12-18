module

public import Erdos361.Certificates.T6TripledWidths.TripleSearch

/-! # Search coverage of the tripled cores at order 32

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The children `2` to `5` below `[1]` at order 32 and target 4. -/
theorem block32_4_1_from2 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [1]
    (extendBits 32 4 1 [] (initBits 32 4)) 2 4 = true := by
  decide +kernel

/-- The children `6` to `7` below `[1]` at order 32 and target 4. -/
theorem block32_4_1_from6 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [1]
    (extendBits 32 4 1 [] (initBits 32 4)) 6 2 = true := by
  decide +kernel

/-- The children `8` to `10` below `[1]` at order 32 and target 4. -/
theorem block32_4_1_from8 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [1]
    (extendBits 32 4 1 [] (initBits 32 4)) 8 3 = true := by
  decide +kernel

/-- The children `11` to `19` below `[1]` at order 32 and target 4. -/
theorem block32_4_1_from11 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [1]
    (extendBits 32 4 1 [] (initBits 32 4)) 11 9 = true := by
  decide +kernel

/-- The children `20` to `31` below `[1]` at order 32 and target 4. -/
theorem block32_4_1_from20 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [1]
    (extendBits 32 4 1 [] (initBits 32 4)) 20 12 = true := by
  decide +kernel

/-- The search below `[1]` at order 32 and target 4. -/
theorem search32_4_1 :
    tripleSearch 32 4 (compositeLeaf 32 4) 9 2
    [1]
    (extendBits 32 4 1 [] (initBits 32 4)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 26
    (block32_4_1_from2)
    (childrenFrom_split 2 24
    (block32_4_1_from6)
    (childrenFrom_split 3 21
    (block32_4_1_from8)
    (childrenFrom_split 9 12
    (block32_4_1_from11)
    (block32_4_1_from20)))))

/-- The children `4` to `5` below `[3]` at order 32 and target 4. -/
theorem block32_4_3_from4 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [3]
    (extendBits 32 4 3 [] (initBits 32 4)) 4 2 = true := by
  decide +kernel

/-- The children `6` to `7` below `[3]` at order 32 and target 4. -/
theorem block32_4_3_from6 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [3]
    (extendBits 32 4 3 [] (initBits 32 4)) 6 2 = true := by
  decide +kernel

/-- The children `8` to `10` below `[3]` at order 32 and target 4. -/
theorem block32_4_3_from8 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [3]
    (extendBits 32 4 3 [] (initBits 32 4)) 8 3 = true := by
  decide +kernel

/-- The children `11` to `31` below `[3]` at order 32 and target 4. -/
theorem block32_4_3_from11 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [3]
    (extendBits 32 4 3 [] (initBits 32 4)) 11 21 = true := by
  decide +kernel

/-- The search below `[3]` at order 32 and target 4. -/
theorem search32_4_3 :
    tripleSearch 32 4 (compositeLeaf 32 4) 9 4
    [3]
    (extendBits 32 4 3 [] (initBits 32 4)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 26
    (block32_4_3_from4)
    (childrenFrom_split 2 24
    (block32_4_3_from6)
    (childrenFrom_split 3 21
    (block32_4_3_from8)
    (block32_4_3_from11))))

/-- The children `6` to `8` below `[5]` at order 32 and target 4. -/
theorem block32_4_5_from6 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [5]
    (extendBits 32 4 5 [] (initBits 32 4)) 6 3 = true := by
  decide +kernel

/-- The children `9` to `20` below `[5]` at order 32 and target 4. -/
theorem block32_4_5_from9 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [5]
    (extendBits 32 4 5 [] (initBits 32 4)) 9 12 = true := by
  decide +kernel

/-- The children `21` to `31` below `[5]` at order 32 and target 4. -/
theorem block32_4_5_from21 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [5]
    (extendBits 32 4 5 [] (initBits 32 4)) 21 11 = true := by
  decide +kernel

/-- The search below `[5]` at order 32 and target 4. -/
theorem search32_4_5 :
    tripleSearch 32 4 (compositeLeaf 32 4) 9 6
    [5]
    (extendBits 32 4 5 [] (initBits 32 4)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 23
    (block32_4_5_from6)
    (childrenFrom_split 12 11
    (block32_4_5_from9)
    (block32_4_5_from21)))

/-- The children `8` to `12` below `[7]` at order 32 and target 4. -/
theorem block32_4_7_from8 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [7]
    (extendBits 32 4 7 [] (initBits 32 4)) 8 5 = true := by
  decide +kernel

/-- The children `13` to `31` below `[7]` at order 32 and target 4. -/
theorem block32_4_7_from13 :
    childrenFrom 32 4 (compositeLeaf 32 4) 8 [7]
    (extendBits 32 4 7 [] (initBits 32 4)) 13 19 = true := by
  decide +kernel

/-- The search below `[7]` at order 32 and target 4. -/
theorem search32_4_7 :
    tripleSearch 32 4 (compositeLeaf 32 4) 9 8
    [7]
    (extendBits 32 4 7 [] (initBits 32 4)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 19
    (block32_4_7_from8)
    (block32_4_7_from13))

/-- The children `2` to `2` below `[]` at order 32 and target 4. -/
theorem block32_4_from2 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 2 1 = true := by
  decide +kernel

/-- The children `4` to `4` below `[]` at order 32 and target 4. -/
theorem block32_4_from4 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 4 1 = true := by
  decide +kernel

/-- The children `6` to `6` below `[]` at order 32 and target 4. -/
theorem block32_4_from6 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 6 1 = true := by
  decide +kernel

/-- The children `8` to `8` below `[]` at order 32 and target 4. -/
theorem block32_4_from8 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 8 1 = true := by
  decide +kernel

/-- The children `9` to `9` below `[]` at order 32 and target 4. -/
theorem block32_4_from9 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 9 1 = true := by
  decide +kernel

/-- The children `10` to `12` below `[]` at order 32 and target 4. -/
theorem block32_4_from10 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 10 3 = true := by
  decide +kernel

/-- The children `13` to `18` below `[]` at order 32 and target 4. -/
theorem block32_4_from13 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 13 6 = true := by
  decide +kernel

/-- The children `19` to `31` below `[]` at order 32 and target 4. -/
theorem block32_4_from19 :
    childrenFrom 32 4 (compositeLeaf 32 4) 9 []
    (initBits 32 4) 19 13 = true := by
  decide +kernel

/-- The search below `[]` at order 32 and target 4. -/
theorem search32_4 :
    tripleSearch 32 4 (compositeLeaf 32 4) 10 1
    []
    (initBits 32 4) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 30
    (childrenFrom_one search32_4_1)
    (childrenFrom_split 1 29
    (block32_4_from2)
    (childrenFrom_split 1 28
    (childrenFrom_one search32_4_3)
    (childrenFrom_split 1 27
    (block32_4_from4)
    (childrenFrom_split 1 26
    (childrenFrom_one search32_4_5)
    (childrenFrom_split 1 25
    (block32_4_from6)
    (childrenFrom_split 1 24
    (childrenFrom_one search32_4_7)
    (childrenFrom_split 1 23
    (block32_4_from8)
    (childrenFrom_split 1 22
    (block32_4_from9)
    (childrenFrom_split 3 19
    (block32_4_from10)
    (childrenFrom_split 6 13
    (block32_4_from13)
    (block32_4_from19))))))))))))

/-- Every core of order 32 omitting 4 is periodic or a unit image of a key. -/
theorem coreSearch32_4 : coreSearch 32 4 10 = true :=
  search32_4

/-- The children `2` to `2` below `[1]` at order 32 and target 8. -/
theorem block32_8_1_from2 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [1]
    (extendBits 32 8 1 [] (initBits 32 8)) 2 1 = true := by
  decide +kernel

/-- The children `3` to `4` below `[1]` at order 32 and target 8. -/
theorem block32_8_1_from3 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [1]
    (extendBits 32 8 1 [] (initBits 32 8)) 3 2 = true := by
  decide +kernel

/-- The children `5` to `9` below `[1]` at order 32 and target 8. -/
theorem block32_8_1_from5 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [1]
    (extendBits 32 8 1 [] (initBits 32 8)) 5 5 = true := by
  decide +kernel

/-- The children `10` to `31` below `[1]` at order 32 and target 8. -/
theorem block32_8_1_from10 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [1]
    (extendBits 32 8 1 [] (initBits 32 8)) 10 22 = true := by
  decide +kernel

/-- The search below `[1]` at order 32 and target 8. -/
theorem search32_8_1 :
    tripleSearch 32 8 (compositeLeaf 32 8) 9 2
    [1]
    (extendBits 32 8 1 [] (initBits 32 8)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 29
    (block32_8_1_from2)
    (childrenFrom_split 2 27
    (block32_8_1_from3)
    (childrenFrom_split 5 22
    (block32_8_1_from5)
    (block32_8_1_from10))))

/-- The children `3` to `8` below `[2]` at order 32 and target 8. -/
theorem block32_8_2_from3 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [2]
    (extendBits 32 8 2 [] (initBits 32 8)) 3 6 = true := by
  decide +kernel

/-- The children `9` to `31` below `[2]` at order 32 and target 8. -/
theorem block32_8_2_from9 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [2]
    (extendBits 32 8 2 [] (initBits 32 8)) 9 23 = true := by
  decide +kernel

/-- The search below `[2]` at order 32 and target 8. -/
theorem search32_8_2 :
    tripleSearch 32 8 (compositeLeaf 32 8) 9 3
    [2]
    (extendBits 32 8 2 [] (initBits 32 8)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 6 23
    (block32_8_2_from3)
    (block32_8_2_from9))

/-- The children `4` to `6` below `[3]` at order 32 and target 8. -/
theorem block32_8_3_from4 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [3]
    (extendBits 32 8 3 [] (initBits 32 8)) 4 3 = true := by
  decide +kernel

/-- The children `7` to `10` below `[3]` at order 32 and target 8. -/
theorem block32_8_3_from7 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [3]
    (extendBits 32 8 3 [] (initBits 32 8)) 7 4 = true := by
  decide +kernel

/-- The children `11` to `31` below `[3]` at order 32 and target 8. -/
theorem block32_8_3_from11 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [3]
    (extendBits 32 8 3 [] (initBits 32 8)) 11 21 = true := by
  decide +kernel

/-- The search below `[3]` at order 32 and target 8. -/
theorem search32_8_3 :
    tripleSearch 32 8 (compositeLeaf 32 8) 9 4
    [3]
    (extendBits 32 8 3 [] (initBits 32 8)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 25
    (block32_8_3_from4)
    (childrenFrom_split 4 21
    (block32_8_3_from7)
    (block32_8_3_from11)))

/-- The children `6` to `8` below `[5]` at order 32 and target 8. -/
theorem block32_8_5_from6 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [5]
    (extendBits 32 8 5 [] (initBits 32 8)) 6 3 = true := by
  decide +kernel

/-- The children `9` to `20` below `[5]` at order 32 and target 8. -/
theorem block32_8_5_from9 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [5]
    (extendBits 32 8 5 [] (initBits 32 8)) 9 12 = true := by
  decide +kernel

/-- The children `21` to `31` below `[5]` at order 32 and target 8. -/
theorem block32_8_5_from21 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [5]
    (extendBits 32 8 5 [] (initBits 32 8)) 21 11 = true := by
  decide +kernel

/-- The search below `[5]` at order 32 and target 8. -/
theorem search32_8_5 :
    tripleSearch 32 8 (compositeLeaf 32 8) 9 6
    [5]
    (extendBits 32 8 5 [] (initBits 32 8)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 23
    (block32_8_5_from6)
    (childrenFrom_split 12 11
    (block32_8_5_from9)
    (block32_8_5_from21)))

/-- The children `8` to `20` below `[7]` at order 32 and target 8. -/
theorem block32_8_7_from8 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [7]
    (extendBits 32 8 7 [] (initBits 32 8)) 8 13 = true := by
  decide +kernel

/-- The children `21` to `31` below `[7]` at order 32 and target 8. -/
theorem block32_8_7_from21 :
    childrenFrom 32 8 (compositeLeaf 32 8) 8 [7]
    (extendBits 32 8 7 [] (initBits 32 8)) 21 11 = true := by
  decide +kernel

/-- The search below `[7]` at order 32 and target 8. -/
theorem search32_8_7 :
    tripleSearch 32 8 (compositeLeaf 32 8) 9 8
    [7]
    (extendBits 32 8 7 [] (initBits 32 8)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 13 11
    (block32_8_7_from8)
    (block32_8_7_from21))

/-- The children `4` to `4` below `[]` at order 32 and target 8. -/
theorem block32_8_from4 :
    childrenFrom 32 8 (compositeLeaf 32 8) 9 []
    (initBits 32 8) 4 1 = true := by
  decide +kernel

/-- The children `6` to `6` below `[]` at order 32 and target 8. -/
theorem block32_8_from6 :
    childrenFrom 32 8 (compositeLeaf 32 8) 9 []
    (initBits 32 8) 6 1 = true := by
  decide +kernel

/-- The children `8` to `10` below `[]` at order 32 and target 8. -/
theorem block32_8_from8 :
    childrenFrom 32 8 (compositeLeaf 32 8) 9 []
    (initBits 32 8) 8 3 = true := by
  decide +kernel

/-- The children `11` to `15` below `[]` at order 32 and target 8. -/
theorem block32_8_from11 :
    childrenFrom 32 8 (compositeLeaf 32 8) 9 []
    (initBits 32 8) 11 5 = true := by
  decide +kernel

/-- The children `16` to `31` below `[]` at order 32 and target 8. -/
theorem block32_8_from16 :
    childrenFrom 32 8 (compositeLeaf 32 8) 9 []
    (initBits 32 8) 16 16 = true := by
  decide +kernel

/-- The search below `[]` at order 32 and target 8. -/
theorem search32_8 :
    tripleSearch 32 8 (compositeLeaf 32 8) 10 1
    []
    (initBits 32 8) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 30
    (childrenFrom_one search32_8_1)
    (childrenFrom_split 1 29
    (childrenFrom_one search32_8_2)
    (childrenFrom_split 1 28
    (childrenFrom_one search32_8_3)
    (childrenFrom_split 1 27
    (block32_8_from4)
    (childrenFrom_split 1 26
    (childrenFrom_one search32_8_5)
    (childrenFrom_split 1 25
    (block32_8_from6)
    (childrenFrom_split 1 24
    (childrenFrom_one search32_8_7)
    (childrenFrom_split 3 21
    (block32_8_from8)
    (childrenFrom_split 5 16
    (block32_8_from11)
    (block32_8_from16))))))))))

/-- Every core of order 32 omitting 8 is periodic or a unit image of a key. -/
theorem coreSearch32_8 : coreSearch 32 8 10 = true :=
  search32_8

/-- The children `2` to `2` below `[1]` at order 32 and target 16. -/
theorem block32_16_1_from2 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [1]
    (extendBits 32 16 1 [] (initBits 32 16)) 2 1 = true := by
  decide +kernel

/-- The children `3` to `3` below `[1]` at order 32 and target 16. -/
theorem block32_16_1_from3 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [1]
    (extendBits 32 16 1 [] (initBits 32 16)) 3 1 = true := by
  decide +kernel

/-- The children `4` to `5` below `[1]` at order 32 and target 16. -/
theorem block32_16_1_from4 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [1]
    (extendBits 32 16 1 [] (initBits 32 16)) 4 2 = true := by
  decide +kernel

/-- The children `6` to `8` below `[1]` at order 32 and target 16. -/
theorem block32_16_1_from6 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [1]
    (extendBits 32 16 1 [] (initBits 32 16)) 6 3 = true := by
  decide +kernel

/-- The children `9` to `26` below `[1]` at order 32 and target 16. -/
theorem block32_16_1_from9 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [1]
    (extendBits 32 16 1 [] (initBits 32 16)) 9 18 = true := by
  decide +kernel

/-- The children `27` to `31` below `[1]` at order 32 and target 16. -/
theorem block32_16_1_from27 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [1]
    (extendBits 32 16 1 [] (initBits 32 16)) 27 5 = true := by
  decide +kernel

/-- The search below `[1]` at order 32 and target 16. -/
theorem search32_16_1 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 2
    [1]
    (extendBits 32 16 1 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 29
    (block32_16_1_from2)
    (childrenFrom_split 1 28
    (block32_16_1_from3)
    (childrenFrom_split 2 26
    (block32_16_1_from4)
    (childrenFrom_split 3 23
    (block32_16_1_from6)
    (childrenFrom_split 18 5
    (block32_16_1_from9)
    (block32_16_1_from27))))))

/-- The children `3` to `5` below `[2]` at order 32 and target 16. -/
theorem block32_16_2_from3 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [2]
    (extendBits 32 16 2 [] (initBits 32 16)) 3 3 = true := by
  decide +kernel

/-- The children `6` to `31` below `[2]` at order 32 and target 16. -/
theorem block32_16_2_from6 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [2]
    (extendBits 32 16 2 [] (initBits 32 16)) 6 26 = true := by
  decide +kernel

/-- The search below `[2]` at order 32 and target 16. -/
theorem search32_16_2 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 3
    [2]
    (extendBits 32 16 2 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 26
    (block32_16_2_from3)
    (block32_16_2_from6))

/-- The children `4` to `5` below `[3]` at order 32 and target 16. -/
theorem block32_16_3_from4 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [3]
    (extendBits 32 16 3 [] (initBits 32 16)) 4 2 = true := by
  decide +kernel

/-- The children `6` to `8` below `[3]` at order 32 and target 16. -/
theorem block32_16_3_from6 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [3]
    (extendBits 32 16 3 [] (initBits 32 16)) 6 3 = true := by
  decide +kernel

/-- The children `9` to `31` below `[3]` at order 32 and target 16. -/
theorem block32_16_3_from9 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [3]
    (extendBits 32 16 3 [] (initBits 32 16)) 9 23 = true := by
  decide +kernel

/-- The search below `[3]` at order 32 and target 16. -/
theorem search32_16_3 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 4
    [3]
    (extendBits 32 16 3 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 26
    (block32_16_3_from4)
    (childrenFrom_split 3 23
    (block32_16_3_from6)
    (block32_16_3_from9)))

/-- The children `5` to `8` below `[4]` at order 32 and target 16. -/
theorem block32_16_4_from5 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [4]
    (extendBits 32 16 4 [] (initBits 32 16)) 5 4 = true := by
  decide +kernel

/-- The children `9` to `31` below `[4]` at order 32 and target 16. -/
theorem block32_16_4_from9 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [4]
    (extendBits 32 16 4 [] (initBits 32 16)) 9 23 = true := by
  decide +kernel

/-- The search below `[4]` at order 32 and target 16. -/
theorem search32_16_4 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 5
    [4]
    (extendBits 32 16 4 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 23
    (block32_16_4_from5)
    (block32_16_4_from9))

/-- The children `6` to `9` below `[5]` at order 32 and target 16. -/
theorem block32_16_5_from6 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [5]
    (extendBits 32 16 5 [] (initBits 32 16)) 6 4 = true := by
  decide +kernel

/-- The children `10` to `31` below `[5]` at order 32 and target 16. -/
theorem block32_16_5_from10 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [5]
    (extendBits 32 16 5 [] (initBits 32 16)) 10 22 = true := by
  decide +kernel

/-- The search below `[5]` at order 32 and target 16. -/
theorem search32_16_5 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 6
    [5]
    (extendBits 32 16 5 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 22
    (block32_16_5_from6)
    (block32_16_5_from10))

/-- The children `7` to `16` below `[6]` at order 32 and target 16. -/
theorem block32_16_6_from7 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [6]
    (extendBits 32 16 6 [] (initBits 32 16)) 7 10 = true := by
  decide +kernel

/-- The children `17` to `31` below `[6]` at order 32 and target 16. -/
theorem block32_16_6_from17 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [6]
    (extendBits 32 16 6 [] (initBits 32 16)) 17 15 = true := by
  decide +kernel

/-- The search below `[6]` at order 32 and target 16. -/
theorem search32_16_6 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 7
    [6]
    (extendBits 32 16 6 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 10 15
    (block32_16_6_from7)
    (block32_16_6_from17))

/-- The children `8` to `19` below `[7]` at order 32 and target 16. -/
theorem block32_16_7_from8 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [7]
    (extendBits 32 16 7 [] (initBits 32 16)) 8 12 = true := by
  decide +kernel

/-- The children `20` to `31` below `[7]` at order 32 and target 16. -/
theorem block32_16_7_from20 :
    childrenFrom 32 16 (compositeLeaf 32 16) 8 [7]
    (extendBits 32 16 7 [] (initBits 32 16)) 20 12 = true := by
  decide +kernel

/-- The search below `[7]` at order 32 and target 16. -/
theorem search32_16_7 :
    tripleSearch 32 16 (compositeLeaf 32 16) 9 8
    [7]
    (extendBits 32 16 7 [] (initBits 32 16)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 12 12
    (block32_16_7_from8)
    (block32_16_7_from20))

/-- The children `8` to `9` below `[]` at order 32 and target 16. -/
theorem block32_16_from8 :
    childrenFrom 32 16 (compositeLeaf 32 16) 9 []
    (initBits 32 16) 8 2 = true := by
  decide +kernel

/-- The children `10` to `10` below `[]` at order 32 and target 16. -/
theorem block32_16_from10 :
    childrenFrom 32 16 (compositeLeaf 32 16) 9 []
    (initBits 32 16) 10 1 = true := by
  decide +kernel

/-- The children `11` to `12` below `[]` at order 32 and target 16. -/
theorem block32_16_from11 :
    childrenFrom 32 16 (compositeLeaf 32 16) 9 []
    (initBits 32 16) 11 2 = true := by
  decide +kernel

/-- The children `13` to `31` below `[]` at order 32 and target 16. -/
theorem block32_16_from13 :
    childrenFrom 32 16 (compositeLeaf 32 16) 9 []
    (initBits 32 16) 13 19 = true := by
  decide +kernel

/-- The search below `[]` at order 32 and target 16. -/
theorem search32_16 :
    tripleSearch 32 16 (compositeLeaf 32 16) 10 1
    []
    (initBits 32 16) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 30
    (childrenFrom_one search32_16_1)
    (childrenFrom_split 1 29
    (childrenFrom_one search32_16_2)
    (childrenFrom_split 1 28
    (childrenFrom_one search32_16_3)
    (childrenFrom_split 1 27
    (childrenFrom_one search32_16_4)
    (childrenFrom_split 1 26
    (childrenFrom_one search32_16_5)
    (childrenFrom_split 1 25
    (childrenFrom_one search32_16_6)
    (childrenFrom_split 1 24
    (childrenFrom_one search32_16_7)
    (childrenFrom_split 2 22
    (block32_16_from8)
    (childrenFrom_split 1 21
    (block32_16_from10)
    (childrenFrom_split 2 19
    (block32_16_from11)
    (block32_16_from13)))))))))))

/-- Every core of order 32 omitting 16 is periodic or a unit image of a key. -/
theorem coreSearch32_16 : coreSearch 32 16 10 = true :=
  search32_16

end Erdos361.Certificates.T6TripledWidths
