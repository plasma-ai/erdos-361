module

public import Erdos361.Certificates.T6TripledWidths.TripleSearch

/-! # Search coverage of the tripled cores at orders 25, 36

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The children `1` to `10` below `[]` at order 25 and target 5. -/
theorem block25_5_from1 :
    childrenFrom 25 5 (compositeLeaf 25 5) 6 []
    (initBits 25 5) 1 10 = true := by
  decide +kernel

/-- The children `11` to `24` below `[]` at order 25 and target 5. -/
theorem block25_5_from11 :
    childrenFrom 25 5 (compositeLeaf 25 5) 6 []
    (initBits 25 5) 11 14 = true := by
  decide +kernel

/-- The search below `[]` at order 25 and target 5. -/
theorem search25_5 :
    tripleSearch 25 5 (compositeLeaf 25 5) 7 1
    []
    (initBits 25 5) = true :=
  tripleSearch_of_children
    (childrenFrom_split 10 14
    (block25_5_from1)
    (block25_5_from11))

/-- Every core of order 25 omitting 5 is periodic or a unit image of a key. -/
theorem coreSearch25_5 : coreSearch 25 5 7 = true :=
  search25_5

/-- The children `3` to `20` below `[2, 1]` at order 36 and target 12. -/
theorem block36_12_1_2_from3 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [2, 1]
    (extendBits 36 12 2 [1] (extendBits 36 12 1 [] (initBits 36 12))) 3 18 = true := by
  decide +kernel

/-- The children `21` to `35` below `[2, 1]` at order 36 and target 12. -/
theorem block36_12_1_2_from21 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [2, 1]
    (extendBits 36 12 2 [1] (extendBits 36 12 1 [] (initBits 36 12))) 21 15 = true := by
  decide +kernel

/-- The search below `[2, 1]` at order 36 and target 12. -/
theorem search36_12_1_2 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 3
    [2, 1]
    (extendBits 36 12 2 [1] (extendBits 36 12 1 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 18 15
    (block36_12_1_2_from3)
    (block36_12_1_2_from21))

/-- The children `4` to `12` below `[3, 1]` at order 36 and target 12. -/
theorem block36_12_1_3_from4 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [3, 1]
    (extendBits 36 12 3 [1] (extendBits 36 12 1 [] (initBits 36 12))) 4 9 = true := by
  decide +kernel

/-- The children `13` to `35` below `[3, 1]` at order 36 and target 12. -/
theorem block36_12_1_3_from13 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [3, 1]
    (extendBits 36 12 3 [1] (extendBits 36 12 1 [] (initBits 36 12))) 13 23 = true := by
  decide +kernel

/-- The search below `[3, 1]` at order 36 and target 12. -/
theorem search36_12_1_3 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 4
    [3, 1]
    (extendBits 36 12 3 [1] (extendBits 36 12 1 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 9 23
    (block36_12_1_3_from4)
    (block36_12_1_3_from13))

/-- The children `6` to `14` below `[5, 1]` at order 36 and target 12. -/
theorem block36_12_1_5_from6 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [5, 1]
    (extendBits 36 12 5 [1] (extendBits 36 12 1 [] (initBits 36 12))) 6 9 = true := by
  decide +kernel

/-- The children `15` to `35` below `[5, 1]` at order 36 and target 12. -/
theorem block36_12_1_5_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [5, 1]
    (extendBits 36 12 5 [1] (extendBits 36 12 1 [] (initBits 36 12))) 15 21 = true := by
  decide +kernel

/-- The search below `[5, 1]` at order 36 and target 12. -/
theorem search36_12_1_5 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 6
    [5, 1]
    (extendBits 36 12 5 [1] (extendBits 36 12 1 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 9 21
    (block36_12_1_5_from6)
    (block36_12_1_5_from15))

/-- The children `8` to `16` below `[7, 1]` at order 36 and target 12. -/
theorem block36_12_1_7_from8 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [7, 1]
    (extendBits 36 12 7 [1] (extendBits 36 12 1 [] (initBits 36 12))) 8 9 = true := by
  decide +kernel

/-- The children `17` to `35` below `[7, 1]` at order 36 and target 12. -/
theorem block36_12_1_7_from17 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [7, 1]
    (extendBits 36 12 7 [1] (extendBits 36 12 1 [] (initBits 36 12))) 17 19 = true := by
  decide +kernel

/-- The search below `[7, 1]` at order 36 and target 12. -/
theorem search36_12_1_7 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 8
    [7, 1]
    (extendBits 36 12 7 [1] (extendBits 36 12 1 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 9 19
    (block36_12_1_7_from8)
    (block36_12_1_7_from17))

/-- The children `4` to `4` below `[1]` at order 36 and target 12. -/
theorem block36_12_1_from4 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [1]
    (extendBits 36 12 1 [] (initBits 36 12)) 4 1 = true := by
  decide +kernel

/-- The children `6` to `6` below `[1]` at order 36 and target 12. -/
theorem block36_12_1_from6 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [1]
    (extendBits 36 12 1 [] (initBits 36 12)) 6 1 = true := by
  decide +kernel

/-- The children `8` to `8` below `[1]` at order 36 and target 12. -/
theorem block36_12_1_from8 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [1]
    (extendBits 36 12 1 [] (initBits 36 12)) 8 1 = true := by
  decide +kernel

/-- The children `9` to `14` below `[1]` at order 36 and target 12. -/
theorem block36_12_1_from9 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [1]
    (extendBits 36 12 1 [] (initBits 36 12)) 9 6 = true := by
  decide +kernel

/-- The children `15` to `35` below `[1]` at order 36 and target 12. -/
theorem block36_12_1_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [1]
    (extendBits 36 12 1 [] (initBits 36 12)) 15 21 = true := by
  decide +kernel

/-- The search below `[1]` at order 36 and target 12. -/
theorem search36_12_1 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 2
    [1]
    (extendBits 36 12 1 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 33
    (childrenFrom_one search36_12_1_2)
    (childrenFrom_split 1 32
    (childrenFrom_one search36_12_1_3)
    (childrenFrom_split 1 31
    (block36_12_1_from4)
    (childrenFrom_split 1 30
    (childrenFrom_one search36_12_1_5)
    (childrenFrom_split 1 29
    (block36_12_1_from6)
    (childrenFrom_split 1 28
    (childrenFrom_one search36_12_1_7)
    (childrenFrom_split 1 27
    (block36_12_1_from8)
    (childrenFrom_split 6 21
    (block36_12_1_from9)
    (block36_12_1_from15)))))))))

/-- The children `3` to `6` below `[2]` at order 36 and target 12. -/
theorem block36_12_2_from3 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [2]
    (extendBits 36 12 2 [] (initBits 36 12)) 3 4 = true := by
  decide +kernel

/-- The children `7` to `8` below `[2]` at order 36 and target 12. -/
theorem block36_12_2_from7 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [2]
    (extendBits 36 12 2 [] (initBits 36 12)) 7 2 = true := by
  decide +kernel

/-- The children `9` to `12` below `[2]` at order 36 and target 12. -/
theorem block36_12_2_from9 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [2]
    (extendBits 36 12 2 [] (initBits 36 12)) 9 4 = true := by
  decide +kernel

/-- The children `13` to `35` below `[2]` at order 36 and target 12. -/
theorem block36_12_2_from13 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [2]
    (extendBits 36 12 2 [] (initBits 36 12)) 13 23 = true := by
  decide +kernel

/-- The search below `[2]` at order 36 and target 12. -/
theorem search36_12_2 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 3
    [2]
    (extendBits 36 12 2 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 29
    (block36_12_2_from3)
    (childrenFrom_split 2 27
    (block36_12_2_from7)
    (childrenFrom_split 4 23
    (block36_12_2_from9)
    (block36_12_2_from13))))

/-- The children `6` to `10` below `[5, 3]` at order 36 and target 12. -/
theorem block36_12_3_5_from6 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [5, 3]
    (extendBits 36 12 5 [3] (extendBits 36 12 3 [] (initBits 36 12))) 6 5 = true := by
  decide +kernel

/-- The children `11` to `22` below `[5, 3]` at order 36 and target 12. -/
theorem block36_12_3_5_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [5, 3]
    (extendBits 36 12 5 [3] (extendBits 36 12 3 [] (initBits 36 12))) 11 12 = true := by
  decide +kernel

/-- The children `23` to `35` below `[5, 3]` at order 36 and target 12. -/
theorem block36_12_3_5_from23 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [5, 3]
    (extendBits 36 12 5 [3] (extendBits 36 12 3 [] (initBits 36 12))) 23 13 = true := by
  decide +kernel

/-- The search below `[5, 3]` at order 36 and target 12. -/
theorem search36_12_3_5 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 6
    [5, 3]
    (extendBits 36 12 5 [3] (extendBits 36 12 3 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 25
    (block36_12_3_5_from6)
    (childrenFrom_split 12 13
    (block36_12_3_5_from11)
    (block36_12_3_5_from23)))

/-- The children `8` to `12` below `[7, 3]` at order 36 and target 12. -/
theorem block36_12_3_7_from8 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [7, 3]
    (extendBits 36 12 7 [3] (extendBits 36 12 3 [] (initBits 36 12))) 8 5 = true := by
  decide +kernel

/-- The children `13` to `35` below `[7, 3]` at order 36 and target 12. -/
theorem block36_12_3_7_from13 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [7, 3]
    (extendBits 36 12 7 [3] (extendBits 36 12 3 [] (initBits 36 12))) 13 23 = true := by
  decide +kernel

/-- The search below `[7, 3]` at order 36 and target 12. -/
theorem search36_12_3_7 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 8
    [7, 3]
    (extendBits 36 12 7 [3] (extendBits 36 12 3 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 23
    (block36_12_3_7_from8)
    (block36_12_3_7_from13))

/-- The children `4` to `4` below `[3]` at order 36 and target 12. -/
theorem block36_12_3_from4 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [3]
    (extendBits 36 12 3 [] (initBits 36 12)) 4 1 = true := by
  decide +kernel

/-- The children `6` to `6` below `[3]` at order 36 and target 12. -/
theorem block36_12_3_from6 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [3]
    (extendBits 36 12 3 [] (initBits 36 12)) 6 1 = true := by
  decide +kernel

/-- The children `8` to `9` below `[3]` at order 36 and target 12. -/
theorem block36_12_3_from8 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [3]
    (extendBits 36 12 3 [] (initBits 36 12)) 8 2 = true := by
  decide +kernel

/-- The children `10` to `10` below `[3]` at order 36 and target 12. -/
theorem block36_12_3_from10 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [3]
    (extendBits 36 12 3 [] (initBits 36 12)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `14` below `[3]` at order 36 and target 12. -/
theorem block36_12_3_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [3]
    (extendBits 36 12 3 [] (initBits 36 12)) 11 4 = true := by
  decide +kernel

/-- The children `15` to `35` below `[3]` at order 36 and target 12. -/
theorem block36_12_3_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [3]
    (extendBits 36 12 3 [] (initBits 36 12)) 15 21 = true := by
  decide +kernel

/-- The search below `[3]` at order 36 and target 12. -/
theorem search36_12_3 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 4
    [3]
    (extendBits 36 12 3 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 31
    (block36_12_3_from4)
    (childrenFrom_split 1 30
    (childrenFrom_one search36_12_3_5)
    (childrenFrom_split 1 29
    (block36_12_3_from6)
    (childrenFrom_split 1 28
    (childrenFrom_one search36_12_3_7)
    (childrenFrom_split 2 26
    (block36_12_3_from8)
    (childrenFrom_split 1 25
    (block36_12_3_from10)
    (childrenFrom_split 4 21
    (block36_12_3_from11)
    (block36_12_3_from15))))))))

/-- The children `10` to `30` below `[9, 5]` at order 36 and target 12. -/
theorem block36_12_5_9_from10 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [9, 5]
    (extendBits 36 12 9 [5] (extendBits 36 12 5 [] (initBits 36 12))) 10 21 = true := by
  decide +kernel

/-- The children `31` to `35` below `[9, 5]` at order 36 and target 12. -/
theorem block36_12_5_9_from31 :
    childrenFrom 36 12 (compositeLeaf 36 12) 8 [9, 5]
    (extendBits 36 12 9 [5] (extendBits 36 12 5 [] (initBits 36 12))) 31 5 = true := by
  decide +kernel

/-- The search below `[9, 5]` at order 36 and target 12. -/
theorem search36_12_5_9 :
    tripleSearch 36 12 (compositeLeaf 36 12) 9 10
    [9, 5]
    (extendBits 36 12 9 [5] (extendBits 36 12 5 [] (initBits 36 12))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 21 5
    (block36_12_5_9_from10)
    (block36_12_5_9_from31))

/-- The children `6` to `8` below `[5]` at order 36 and target 12. -/
theorem block36_12_5_from6 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [5]
    (extendBits 36 12 5 [] (initBits 36 12)) 6 3 = true := by
  decide +kernel

/-- The children `10` to `10` below `[5]` at order 36 and target 12. -/
theorem block36_12_5_from10 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [5]
    (extendBits 36 12 5 [] (initBits 36 12)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `14` below `[5]` at order 36 and target 12. -/
theorem block36_12_5_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [5]
    (extendBits 36 12 5 [] (initBits 36 12)) 11 4 = true := by
  decide +kernel

/-- The children `15` to `35` below `[5]` at order 36 and target 12. -/
theorem block36_12_5_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [5]
    (extendBits 36 12 5 [] (initBits 36 12)) 15 21 = true := by
  decide +kernel

/-- The search below `[5]` at order 36 and target 12. -/
theorem search36_12_5 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 6
    [5]
    (extendBits 36 12 5 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 27
    (block36_12_5_from6)
    (childrenFrom_split 1 26
    (childrenFrom_one search36_12_5_9)
    (childrenFrom_split 1 25
    (block36_12_5_from10)
    (childrenFrom_split 4 21
    (block36_12_5_from11)
    (block36_12_5_from15)))))

/-- The children `8` to `8` below `[7]` at order 36 and target 12. -/
theorem block36_12_7_from8 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [7]
    (extendBits 36 12 7 [] (initBits 36 12)) 8 1 = true := by
  decide +kernel

/-- The children `9` to `9` below `[7]` at order 36 and target 12. -/
theorem block36_12_7_from9 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [7]
    (extendBits 36 12 7 [] (initBits 36 12)) 9 1 = true := by
  decide +kernel

/-- The children `10` to `10` below `[7]` at order 36 and target 12. -/
theorem block36_12_7_from10 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [7]
    (extendBits 36 12 7 [] (initBits 36 12)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `14` below `[7]` at order 36 and target 12. -/
theorem block36_12_7_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [7]
    (extendBits 36 12 7 [] (initBits 36 12)) 11 4 = true := by
  decide +kernel

/-- The children `15` to `35` below `[7]` at order 36 and target 12. -/
theorem block36_12_7_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [7]
    (extendBits 36 12 7 [] (initBits 36 12)) 15 21 = true := by
  decide +kernel

/-- The search below `[7]` at order 36 and target 12. -/
theorem search36_12_7 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 8
    [7]
    (extendBits 36 12 7 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 27
    (block36_12_7_from8)
    (childrenFrom_split 1 26
    (block36_12_7_from9)
    (childrenFrom_split 1 25
    (block36_12_7_from10)
    (childrenFrom_split 4 21
    (block36_12_7_from11)
    (block36_12_7_from15)))))

/-- The children `9` to `10` below `[8]` at order 36 and target 12. -/
theorem block36_12_8_from9 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [8]
    (extendBits 36 12 8 [] (initBits 36 12)) 9 2 = true := by
  decide +kernel

/-- The children `11` to `35` below `[8]` at order 36 and target 12. -/
theorem block36_12_8_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [8]
    (extendBits 36 12 8 [] (initBits 36 12)) 11 25 = true := by
  decide +kernel

/-- The search below `[8]` at order 36 and target 12. -/
theorem search36_12_8 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 9
    [8]
    (extendBits 36 12 8 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 25
    (block36_12_8_from9)
    (block36_12_8_from11))

/-- The children `10` to `10` below `[9]` at order 36 and target 12. -/
theorem block36_12_9_from10 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [9]
    (extendBits 36 12 9 [] (initBits 36 12)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `14` below `[9]` at order 36 and target 12. -/
theorem block36_12_9_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [9]
    (extendBits 36 12 9 [] (initBits 36 12)) 11 4 = true := by
  decide +kernel

/-- The children `15` to `35` below `[9]` at order 36 and target 12. -/
theorem block36_12_9_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [9]
    (extendBits 36 12 9 [] (initBits 36 12)) 15 21 = true := by
  decide +kernel

/-- The search below `[9]` at order 36 and target 12. -/
theorem search36_12_9 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 10
    [9]
    (extendBits 36 12 9 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 25
    (block36_12_9_from10)
    (childrenFrom_split 4 21
    (block36_12_9_from11)
    (block36_12_9_from15)))

/-- The children `11` to `16` below `[10]` at order 36 and target 12. -/
theorem block36_12_10_from11 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [10]
    (extendBits 36 12 10 [] (initBits 36 12)) 11 6 = true := by
  decide +kernel

/-- The children `17` to `35` below `[10]` at order 36 and target 12. -/
theorem block36_12_10_from17 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [10]
    (extendBits 36 12 10 [] (initBits 36 12)) 17 19 = true := by
  decide +kernel

/-- The search below `[10]` at order 36 and target 12. -/
theorem search36_12_10 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 11
    [10]
    (extendBits 36 12 10 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 6 19
    (block36_12_10_from11)
    (block36_12_10_from17))

/-- The children `12` to `21` below `[11]` at order 36 and target 12. -/
theorem block36_12_11_from12 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [11]
    (extendBits 36 12 11 [] (initBits 36 12)) 12 10 = true := by
  decide +kernel

/-- The children `22` to `35` below `[11]` at order 36 and target 12. -/
theorem block36_12_11_from22 :
    childrenFrom 36 12 (compositeLeaf 36 12) 9 [11]
    (extendBits 36 12 11 [] (initBits 36 12)) 22 14 = true := by
  decide +kernel

/-- The search below `[11]` at order 36 and target 12. -/
theorem search36_12_11 :
    tripleSearch 36 12 (compositeLeaf 36 12) 10 12
    [11]
    (extendBits 36 12 11 [] (initBits 36 12)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 10 14
    (block36_12_11_from12)
    (block36_12_11_from22))

/-- The children `4` to `4` below `[]` at order 36 and target 12. -/
theorem block36_12_from4 :
    childrenFrom 36 12 (compositeLeaf 36 12) 10 []
    (initBits 36 12) 4 1 = true := by
  decide +kernel

/-- The children `6` to `6` below `[]` at order 36 and target 12. -/
theorem block36_12_from6 :
    childrenFrom 36 12 (compositeLeaf 36 12) 10 []
    (initBits 36 12) 6 1 = true := by
  decide +kernel

/-- The children `12` to `14` below `[]` at order 36 and target 12. -/
theorem block36_12_from12 :
    childrenFrom 36 12 (compositeLeaf 36 12) 10 []
    (initBits 36 12) 12 3 = true := by
  decide +kernel

/-- The children `15` to `19` below `[]` at order 36 and target 12. -/
theorem block36_12_from15 :
    childrenFrom 36 12 (compositeLeaf 36 12) 10 []
    (initBits 36 12) 15 5 = true := by
  decide +kernel

/-- The children `20` to `35` below `[]` at order 36 and target 12. -/
theorem block36_12_from20 :
    childrenFrom 36 12 (compositeLeaf 36 12) 10 []
    (initBits 36 12) 20 16 = true := by
  decide +kernel

/-- The search below `[]` at order 36 and target 12. -/
theorem search36_12 :
    tripleSearch 36 12 (compositeLeaf 36 12) 11 1
    []
    (initBits 36 12) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 34
    (childrenFrom_one search36_12_1)
    (childrenFrom_split 1 33
    (childrenFrom_one search36_12_2)
    (childrenFrom_split 1 32
    (childrenFrom_one search36_12_3)
    (childrenFrom_split 1 31
    (block36_12_from4)
    (childrenFrom_split 1 30
    (childrenFrom_one search36_12_5)
    (childrenFrom_split 1 29
    (block36_12_from6)
    (childrenFrom_split 1 28
    (childrenFrom_one search36_12_7)
    (childrenFrom_split 1 27
    (childrenFrom_one search36_12_8)
    (childrenFrom_split 1 26
    (childrenFrom_one search36_12_9)
    (childrenFrom_split 1 25
    (childrenFrom_one search36_12_10)
    (childrenFrom_split 1 24
    (childrenFrom_one search36_12_11)
    (childrenFrom_split 3 21
    (block36_12_from12)
    (childrenFrom_split 5 16
    (block36_12_from15)
    (block36_12_from20))))))))))))))

/-- Every core of order 36 omitting 12 is periodic or a unit image of a key. -/
theorem coreSearch36_12 : coreSearch 36 12 11 = true :=
  search36_12

end Erdos361.Certificates.T6TripledWidths
