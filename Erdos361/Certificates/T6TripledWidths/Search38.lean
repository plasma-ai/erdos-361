module

public import Erdos361.Certificates.T6TripledWidths.TripleSearch

/-! # Search coverage of the tripled cores at order 38

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The children `5` to `5` below `[4, 3]` at order 38 and target 2. -/
theorem block38_2_3_4_from5 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [4, 3]
    (extendBits 38 2 4 [3] (extendBits 38 2 3 [] (initBits 38 2))) 5 1 = true := by
  decide +kernel

/-- The children `6` to `6` below `[4, 3]` at order 38 and target 2. -/
theorem block38_2_3_4_from6 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [4, 3]
    (extendBits 38 2 4 [3] (extendBits 38 2 3 [] (initBits 38 2))) 6 1 = true := by
  decide +kernel

/-- The children `7` to `8` below `[4, 3]` at order 38 and target 2. -/
theorem block38_2_3_4_from7 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [4, 3]
    (extendBits 38 2 4 [3] (extendBits 38 2 3 [] (initBits 38 2))) 7 2 = true := by
  decide +kernel

/-- The children `9` to `12` below `[4, 3]` at order 38 and target 2. -/
theorem block38_2_3_4_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [4, 3]
    (extendBits 38 2 4 [3] (extendBits 38 2 3 [] (initBits 38 2))) 9 4 = true := by
  decide +kernel

/-- The children `13` to `37` below `[4, 3]` at order 38 and target 2. -/
theorem block38_2_3_4_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [4, 3]
    (extendBits 38 2 4 [3] (extendBits 38 2 3 [] (initBits 38 2))) 13 25 = true := by
  decide +kernel

/-- The search below `[4, 3]` at order 38 and target 2. -/
theorem search38_2_3_4 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 5
    [4, 3]
    (extendBits 38 2 4 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 32
    (block38_2_3_4_from5)
    (childrenFrom_split 1 31
    (block38_2_3_4_from6)
    (childrenFrom_split 2 29
    (block38_2_3_4_from7)
    (childrenFrom_split 4 25
    (block38_2_3_4_from9)
    (block38_2_3_4_from13)))))

/-- The children `6` to `6` below `[5, 3]` at order 38 and target 2. -/
theorem block38_2_3_5_from6 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 3]
    (extendBits 38 2 5 [3] (extendBits 38 2 3 [] (initBits 38 2))) 6 1 = true := by
  decide +kernel

/-- The children `7` to `7` below `[5, 3]` at order 38 and target 2. -/
theorem block38_2_3_5_from7 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 3]
    (extendBits 38 2 5 [3] (extendBits 38 2 3 [] (initBits 38 2))) 7 1 = true := by
  decide +kernel

/-- The children `8` to `9` below `[5, 3]` at order 38 and target 2. -/
theorem block38_2_3_5_from8 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 3]
    (extendBits 38 2 5 [3] (extendBits 38 2 3 [] (initBits 38 2))) 8 2 = true := by
  decide +kernel

/-- The children `10` to `13` below `[5, 3]` at order 38 and target 2. -/
theorem block38_2_3_5_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 3]
    (extendBits 38 2 5 [3] (extendBits 38 2 3 [] (initBits 38 2))) 10 4 = true := by
  decide +kernel

/-- The children `14` to `37` below `[5, 3]` at order 38 and target 2. -/
theorem block38_2_3_5_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 3]
    (extendBits 38 2 5 [3] (extendBits 38 2 3 [] (initBits 38 2))) 14 24 = true := by
  decide +kernel

/-- The search below `[5, 3]` at order 38 and target 2. -/
theorem search38_2_3_5 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 6
    [5, 3]
    (extendBits 38 2 5 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 31
    (block38_2_3_5_from6)
    (childrenFrom_split 1 30
    (block38_2_3_5_from7)
    (childrenFrom_split 2 28
    (block38_2_3_5_from8)
    (childrenFrom_split 4 24
    (block38_2_3_5_from10)
    (block38_2_3_5_from14)))))

/-- The children `7` to `8` below `[6, 3]` at order 38 and target 2. -/
theorem block38_2_3_6_from7 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 3]
    (extendBits 38 2 6 [3] (extendBits 38 2 3 [] (initBits 38 2))) 7 2 = true := by
  decide +kernel

/-- The children `9` to `11` below `[6, 3]` at order 38 and target 2. -/
theorem block38_2_3_6_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 3]
    (extendBits 38 2 6 [3] (extendBits 38 2 3 [] (initBits 38 2))) 9 3 = true := by
  decide +kernel

/-- The children `12` to `37` below `[6, 3]` at order 38 and target 2. -/
theorem block38_2_3_6_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 3]
    (extendBits 38 2 6 [3] (extendBits 38 2 3 [] (initBits 38 2))) 12 26 = true := by
  decide +kernel

/-- The search below `[6, 3]` at order 38 and target 2. -/
theorem search38_2_3_6 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 7
    [6, 3]
    (extendBits 38 2 6 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 29
    (block38_2_3_6_from7)
    (childrenFrom_split 3 26
    (block38_2_3_6_from9)
    (block38_2_3_6_from12)))

/-- The children `8` to `9` below `[7, 3]` at order 38 and target 2. -/
theorem block38_2_3_7_from8 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 3]
    (extendBits 38 2 7 [3] (extendBits 38 2 3 [] (initBits 38 2))) 8 2 = true := by
  decide +kernel

/-- The children `10` to `11` below `[7, 3]` at order 38 and target 2. -/
theorem block38_2_3_7_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 3]
    (extendBits 38 2 7 [3] (extendBits 38 2 3 [] (initBits 38 2))) 10 2 = true := by
  decide +kernel

/-- The children `12` to `17` below `[7, 3]` at order 38 and target 2. -/
theorem block38_2_3_7_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 3]
    (extendBits 38 2 7 [3] (extendBits 38 2 3 [] (initBits 38 2))) 12 6 = true := by
  decide +kernel

/-- The children `18` to `37` below `[7, 3]` at order 38 and target 2. -/
theorem block38_2_3_7_from18 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 3]
    (extendBits 38 2 7 [3] (extendBits 38 2 3 [] (initBits 38 2))) 18 20 = true := by
  decide +kernel

/-- The search below `[7, 3]` at order 38 and target 2. -/
theorem search38_2_3_7 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 8
    [7, 3]
    (extendBits 38 2 7 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 28
    (block38_2_3_7_from8)
    (childrenFrom_split 2 26
    (block38_2_3_7_from10)
    (childrenFrom_split 6 20
    (block38_2_3_7_from12)
    (block38_2_3_7_from18))))

/-- The children `9` to `16` below `[8, 3]` at order 38 and target 2. -/
theorem block38_2_3_8_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 3]
    (extendBits 38 2 8 [3] (extendBits 38 2 3 [] (initBits 38 2))) 9 8 = true := by
  decide +kernel

/-- The children `17` to `37` below `[8, 3]` at order 38 and target 2. -/
theorem block38_2_3_8_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 3]
    (extendBits 38 2 8 [3] (extendBits 38 2 3 [] (initBits 38 2))) 17 21 = true := by
  decide +kernel

/-- The search below `[8, 3]` at order 38 and target 2. -/
theorem search38_2_3_8 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 9
    [8, 3]
    (extendBits 38 2 8 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 8 21
    (block38_2_3_8_from9)
    (block38_2_3_8_from17))

/-- The children `10` to `13` below `[9, 3]` at order 38 and target 2. -/
theorem block38_2_3_9_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 3]
    (extendBits 38 2 9 [3] (extendBits 38 2 3 [] (initBits 38 2))) 10 4 = true := by
  decide +kernel

/-- The children `14` to `37` below `[9, 3]` at order 38 and target 2. -/
theorem block38_2_3_9_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 3]
    (extendBits 38 2 9 [3] (extendBits 38 2 3 [] (initBits 38 2))) 14 24 = true := by
  decide +kernel

/-- The search below `[9, 3]` at order 38 and target 2. -/
theorem search38_2_3_9 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 10
    [9, 3]
    (extendBits 38 2 9 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 24
    (block38_2_3_9_from10)
    (block38_2_3_9_from14))

/-- The children `11` to `17` below `[10, 3]` at order 38 and target 2. -/
theorem block38_2_3_10_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 3]
    (extendBits 38 2 10 [3] (extendBits 38 2 3 [] (initBits 38 2))) 11 7 = true := by
  decide +kernel

/-- The children `18` to `37` below `[10, 3]` at order 38 and target 2. -/
theorem block38_2_3_10_from18 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 3]
    (extendBits 38 2 10 [3] (extendBits 38 2 3 [] (initBits 38 2))) 18 20 = true := by
  decide +kernel

/-- The search below `[10, 3]` at order 38 and target 2. -/
theorem search38_2_3_10 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 11
    [10, 3]
    (extendBits 38 2 10 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 7 20
    (block38_2_3_10_from11)
    (block38_2_3_10_from18))

/-- The children `12` to `16` below `[11, 3]` at order 38 and target 2. -/
theorem block38_2_3_11_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [11, 3]
    (extendBits 38 2 11 [3] (extendBits 38 2 3 [] (initBits 38 2))) 12 5 = true := by
  decide +kernel

/-- The children `17` to `37` below `[11, 3]` at order 38 and target 2. -/
theorem block38_2_3_11_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [11, 3]
    (extendBits 38 2 11 [3] (extendBits 38 2 3 [] (initBits 38 2))) 17 21 = true := by
  decide +kernel

/-- The search below `[11, 3]` at order 38 and target 2. -/
theorem search38_2_3_11 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 12
    [11, 3]
    (extendBits 38 2 11 [3] (extendBits 38 2 3 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 21
    (block38_2_3_11_from12)
    (block38_2_3_11_from17))

/-- The children `12` to `12` below `[3]` at order 38 and target 2. -/
theorem block38_2_3_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [3]
    (extendBits 38 2 3 [] (initBits 38 2)) 12 1 = true := by
  decide +kernel

/-- The children `13` to `13` below `[3]` at order 38 and target 2. -/
theorem block38_2_3_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [3]
    (extendBits 38 2 3 [] (initBits 38 2)) 13 1 = true := by
  decide +kernel

/-- The children `14` to `14` below `[3]` at order 38 and target 2. -/
theorem block38_2_3_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [3]
    (extendBits 38 2 3 [] (initBits 38 2)) 14 1 = true := by
  decide +kernel

/-- The children `15` to `16` below `[3]` at order 38 and target 2. -/
theorem block38_2_3_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [3]
    (extendBits 38 2 3 [] (initBits 38 2)) 15 2 = true := by
  decide +kernel

/-- The children `17` to `26` below `[3]` at order 38 and target 2. -/
theorem block38_2_3_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [3]
    (extendBits 38 2 3 [] (initBits 38 2)) 17 10 = true := by
  decide +kernel

/-- The children `27` to `37` below `[3]` at order 38 and target 2. -/
theorem block38_2_3_from27 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [3]
    (extendBits 38 2 3 [] (initBits 38 2)) 27 11 = true := by
  decide +kernel

/-- The search below `[3]` at order 38 and target 2. -/
theorem search38_2_3 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 4
    [3]
    (extendBits 38 2 3 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 33
    (childrenFrom_one search38_2_3_4)
    (childrenFrom_split 1 32
    (childrenFrom_one search38_2_3_5)
    (childrenFrom_split 1 31
    (childrenFrom_one search38_2_3_6)
    (childrenFrom_split 1 30
    (childrenFrom_one search38_2_3_7)
    (childrenFrom_split 1 29
    (childrenFrom_one search38_2_3_8)
    (childrenFrom_split 1 28
    (childrenFrom_one search38_2_3_9)
    (childrenFrom_split 1 27
    (childrenFrom_one search38_2_3_10)
    (childrenFrom_split 1 26
    (childrenFrom_one search38_2_3_11)
    (childrenFrom_split 1 25
    (block38_2_3_from12)
    (childrenFrom_split 1 24
    (block38_2_3_from13)
    (childrenFrom_split 1 23
    (block38_2_3_from14)
    (childrenFrom_split 2 21
    (block38_2_3_from15)
    (childrenFrom_split 10 11
    (block38_2_3_from17)
    (block38_2_3_from27))))))))))))))

/-- The children `6` to `8` below `[5, 4]` at order 38 and target 2. -/
theorem block38_2_4_5_from6 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 4]
    (extendBits 38 2 5 [4] (extendBits 38 2 4 [] (initBits 38 2))) 6 3 = true := by
  decide +kernel

/-- The children `9` to `15` below `[5, 4]` at order 38 and target 2. -/
theorem block38_2_4_5_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 4]
    (extendBits 38 2 5 [4] (extendBits 38 2 4 [] (initBits 38 2))) 9 7 = true := by
  decide +kernel

/-- The children `16` to `37` below `[5, 4]` at order 38 and target 2. -/
theorem block38_2_4_5_from16 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [5, 4]
    (extendBits 38 2 5 [4] (extendBits 38 2 4 [] (initBits 38 2))) 16 22 = true := by
  decide +kernel

/-- The search below `[5, 4]` at order 38 and target 2. -/
theorem search38_2_4_5 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 6
    [5, 4]
    (extendBits 38 2 5 [4] (extendBits 38 2 4 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 29
    (block38_2_4_5_from6)
    (childrenFrom_split 7 22
    (block38_2_4_5_from9)
    (block38_2_4_5_from16)))

/-- The children `7` to `9` below `[6, 4]` at order 38 and target 2. -/
theorem block38_2_4_6_from7 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 4]
    (extendBits 38 2 6 [4] (extendBits 38 2 4 [] (initBits 38 2))) 7 3 = true := by
  decide +kernel

/-- The children `10` to `37` below `[6, 4]` at order 38 and target 2. -/
theorem block38_2_4_6_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 4]
    (extendBits 38 2 6 [4] (extendBits 38 2 4 [] (initBits 38 2))) 10 28 = true := by
  decide +kernel

/-- The search below `[6, 4]` at order 38 and target 2. -/
theorem search38_2_4_6 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 7
    [6, 4]
    (extendBits 38 2 6 [4] (extendBits 38 2 4 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 28
    (block38_2_4_6_from7)
    (block38_2_4_6_from10))

/-- The children `8` to `10` below `[7, 4]` at order 38 and target 2. -/
theorem block38_2_4_7_from8 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 4]
    (extendBits 38 2 7 [4] (extendBits 38 2 4 [] (initBits 38 2))) 8 3 = true := by
  decide +kernel

/-- The children `11` to `18` below `[7, 4]` at order 38 and target 2. -/
theorem block38_2_4_7_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 4]
    (extendBits 38 2 7 [4] (extendBits 38 2 4 [] (initBits 38 2))) 11 8 = true := by
  decide +kernel

/-- The children `19` to `37` below `[7, 4]` at order 38 and target 2. -/
theorem block38_2_4_7_from19 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 4]
    (extendBits 38 2 7 [4] (extendBits 38 2 4 [] (initBits 38 2))) 19 19 = true := by
  decide +kernel

/-- The search below `[7, 4]` at order 38 and target 2. -/
theorem search38_2_4_7 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 8
    [7, 4]
    (extendBits 38 2 7 [4] (extendBits 38 2 4 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 27
    (block38_2_4_7_from8)
    (childrenFrom_split 8 19
    (block38_2_4_7_from11)
    (block38_2_4_7_from19)))

/-- The children `9` to `18` below `[8, 4]` at order 38 and target 2. -/
theorem block38_2_4_8_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 4]
    (extendBits 38 2 8 [4] (extendBits 38 2 4 [] (initBits 38 2))) 9 10 = true := by
  decide +kernel

/-- The children `19` to `37` below `[8, 4]` at order 38 and target 2. -/
theorem block38_2_4_8_from19 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 4]
    (extendBits 38 2 8 [4] (extendBits 38 2 4 [] (initBits 38 2))) 19 19 = true := by
  decide +kernel

/-- The search below `[8, 4]` at order 38 and target 2. -/
theorem search38_2_4_8 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 9
    [8, 4]
    (extendBits 38 2 8 [4] (extendBits 38 2 4 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 10 19
    (block38_2_4_8_from9)
    (block38_2_4_8_from19))

/-- The children `10` to `29` below `[9, 4]` at order 38 and target 2. -/
theorem block38_2_4_9_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 4]
    (extendBits 38 2 9 [4] (extendBits 38 2 4 [] (initBits 38 2))) 10 20 = true := by
  decide +kernel

/-- The children `30` to `37` below `[9, 4]` at order 38 and target 2. -/
theorem block38_2_4_9_from30 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 4]
    (extendBits 38 2 9 [4] (extendBits 38 2 4 [] (initBits 38 2))) 30 8 = true := by
  decide +kernel

/-- The search below `[9, 4]` at order 38 and target 2. -/
theorem search38_2_4_9 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 10
    [9, 4]
    (extendBits 38 2 9 [4] (extendBits 38 2 4 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 20 8
    (block38_2_4_9_from10)
    (block38_2_4_9_from30))

/-- The children `10` to `10` below `[4]` at order 38 and target 2. -/
theorem block38_2_4_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [4]
    (extendBits 38 2 4 [] (initBits 38 2)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `11` below `[4]` at order 38 and target 2. -/
theorem block38_2_4_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [4]
    (extendBits 38 2 4 [] (initBits 38 2)) 11 1 = true := by
  decide +kernel

/-- The children `12` to `13` below `[4]` at order 38 and target 2. -/
theorem block38_2_4_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [4]
    (extendBits 38 2 4 [] (initBits 38 2)) 12 2 = true := by
  decide +kernel

/-- The children `14` to `16` below `[4]` at order 38 and target 2. -/
theorem block38_2_4_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [4]
    (extendBits 38 2 4 [] (initBits 38 2)) 14 3 = true := by
  decide +kernel

/-- The children `17` to `37` below `[4]` at order 38 and target 2. -/
theorem block38_2_4_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [4]
    (extendBits 38 2 4 [] (initBits 38 2)) 17 21 = true := by
  decide +kernel

/-- The search below `[4]` at order 38 and target 2. -/
theorem search38_2_4 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 5
    [4]
    (extendBits 38 2 4 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 32
    (childrenFrom_one search38_2_4_5)
    (childrenFrom_split 1 31
    (childrenFrom_one search38_2_4_6)
    (childrenFrom_split 1 30
    (childrenFrom_one search38_2_4_7)
    (childrenFrom_split 1 29
    (childrenFrom_one search38_2_4_8)
    (childrenFrom_split 1 28
    (childrenFrom_one search38_2_4_9)
    (childrenFrom_split 1 27
    (block38_2_4_from10)
    (childrenFrom_split 1 26
    (block38_2_4_from11)
    (childrenFrom_split 2 24
    (block38_2_4_from12)
    (childrenFrom_split 3 21
    (block38_2_4_from14)
    (block38_2_4_from17))))))))))

/-- The children `7` to `9` below `[6, 5]` at order 38 and target 2. -/
theorem block38_2_5_6_from7 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 5]
    (extendBits 38 2 6 [5] (extendBits 38 2 5 [] (initBits 38 2))) 7 3 = true := by
  decide +kernel

/-- The children `10` to `37` below `[6, 5]` at order 38 and target 2. -/
theorem block38_2_5_6_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [6, 5]
    (extendBits 38 2 6 [5] (extendBits 38 2 5 [] (initBits 38 2))) 10 28 = true := by
  decide +kernel

/-- The search below `[6, 5]` at order 38 and target 2. -/
theorem search38_2_5_6 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 7
    [6, 5]
    (extendBits 38 2 6 [5] (extendBits 38 2 5 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 28
    (block38_2_5_6_from7)
    (block38_2_5_6_from10))

/-- The children `8` to `8` below `[7, 5]` at order 38 and target 2. -/
theorem block38_2_5_7_from8 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 5]
    (extendBits 38 2 7 [5] (extendBits 38 2 5 [] (initBits 38 2))) 8 1 = true := by
  decide +kernel

/-- The children `9` to `10` below `[7, 5]` at order 38 and target 2. -/
theorem block38_2_5_7_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 5]
    (extendBits 38 2 7 [5] (extendBits 38 2 5 [] (initBits 38 2))) 9 2 = true := by
  decide +kernel

/-- The children `11` to `13` below `[7, 5]` at order 38 and target 2. -/
theorem block38_2_5_7_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 5]
    (extendBits 38 2 7 [5] (extendBits 38 2 5 [] (initBits 38 2))) 11 3 = true := by
  decide +kernel

/-- The children `14` to `37` below `[7, 5]` at order 38 and target 2. -/
theorem block38_2_5_7_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 5]
    (extendBits 38 2 7 [5] (extendBits 38 2 5 [] (initBits 38 2))) 14 24 = true := by
  decide +kernel

/-- The search below `[7, 5]` at order 38 and target 2. -/
theorem search38_2_5_7 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 8
    [7, 5]
    (extendBits 38 2 7 [5] (extendBits 38 2 5 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 29
    (block38_2_5_7_from8)
    (childrenFrom_split 2 27
    (block38_2_5_7_from9)
    (childrenFrom_split 3 24
    (block38_2_5_7_from11)
    (block38_2_5_7_from14))))

/-- The children `9` to `13` below `[8, 5]` at order 38 and target 2. -/
theorem block38_2_5_8_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 5]
    (extendBits 38 2 8 [5] (extendBits 38 2 5 [] (initBits 38 2))) 9 5 = true := by
  decide +kernel

/-- The children `14` to `37` below `[8, 5]` at order 38 and target 2. -/
theorem block38_2_5_8_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 5]
    (extendBits 38 2 8 [5] (extendBits 38 2 5 [] (initBits 38 2))) 14 24 = true := by
  decide +kernel

/-- The search below `[8, 5]` at order 38 and target 2. -/
theorem search38_2_5_8 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 9
    [8, 5]
    (extendBits 38 2 8 [5] (extendBits 38 2 5 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 24
    (block38_2_5_8_from9)
    (block38_2_5_8_from14))

/-- The children `10` to `12` below `[9, 5]` at order 38 and target 2. -/
theorem block38_2_5_9_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 5]
    (extendBits 38 2 9 [5] (extendBits 38 2 5 [] (initBits 38 2))) 10 3 = true := by
  decide +kernel

/-- The children `13` to `15` below `[9, 5]` at order 38 and target 2. -/
theorem block38_2_5_9_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 5]
    (extendBits 38 2 9 [5] (extendBits 38 2 5 [] (initBits 38 2))) 13 3 = true := by
  decide +kernel

/-- The children `16` to `37` below `[9, 5]` at order 38 and target 2. -/
theorem block38_2_5_9_from16 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 5]
    (extendBits 38 2 9 [5] (extendBits 38 2 5 [] (initBits 38 2))) 16 22 = true := by
  decide +kernel

/-- The search below `[9, 5]` at order 38 and target 2. -/
theorem search38_2_5_9 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 10
    [9, 5]
    (extendBits 38 2 9 [5] (extendBits 38 2 5 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 3 25
    (block38_2_5_9_from10)
    (childrenFrom_split 3 22
    (block38_2_5_9_from13)
    (block38_2_5_9_from16)))

/-- The children `11` to `22` below `[10, 5]` at order 38 and target 2. -/
theorem block38_2_5_10_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 5]
    (extendBits 38 2 10 [5] (extendBits 38 2 5 [] (initBits 38 2))) 11 12 = true := by
  decide +kernel

/-- The children `23` to `37` below `[10, 5]` at order 38 and target 2. -/
theorem block38_2_5_10_from23 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 5]
    (extendBits 38 2 10 [5] (extendBits 38 2 5 [] (initBits 38 2))) 23 15 = true := by
  decide +kernel

/-- The search below `[10, 5]` at order 38 and target 2. -/
theorem search38_2_5_10 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 11
    [10, 5]
    (extendBits 38 2 10 [5] (extendBits 38 2 5 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 12 15
    (block38_2_5_10_from11)
    (block38_2_5_10_from23))

/-- The children `11` to `11` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 11 1 = true := by
  decide +kernel

/-- The children `12` to `12` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 12 1 = true := by
  decide +kernel

/-- The children `13` to `13` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 13 1 = true := by
  decide +kernel

/-- The children `14` to `14` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 14 1 = true := by
  decide +kernel

/-- The children `15` to `16` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 15 2 = true := by
  decide +kernel

/-- The children `17` to `24` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 17 8 = true := by
  decide +kernel

/-- The children `25` to `37` below `[5]` at order 38 and target 2. -/
theorem block38_2_5_from25 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [5]
    (extendBits 38 2 5 [] (initBits 38 2)) 25 13 = true := by
  decide +kernel

/-- The search below `[5]` at order 38 and target 2. -/
theorem search38_2_5 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 6
    [5]
    (extendBits 38 2 5 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 31
    (childrenFrom_one search38_2_5_6)
    (childrenFrom_split 1 30
    (childrenFrom_one search38_2_5_7)
    (childrenFrom_split 1 29
    (childrenFrom_one search38_2_5_8)
    (childrenFrom_split 1 28
    (childrenFrom_one search38_2_5_9)
    (childrenFrom_split 1 27
    (childrenFrom_one search38_2_5_10)
    (childrenFrom_split 1 26
    (block38_2_5_from11)
    (childrenFrom_split 1 25
    (block38_2_5_from12)
    (childrenFrom_split 1 24
    (block38_2_5_from13)
    (childrenFrom_split 1 23
    (block38_2_5_from14)
    (childrenFrom_split 2 21
    (block38_2_5_from15)
    (childrenFrom_split 8 13
    (block38_2_5_from17)
    (block38_2_5_from25))))))))))))

/-- The children `8` to `11` below `[7, 6]` at order 38 and target 2. -/
theorem block38_2_6_7_from8 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 6]
    (extendBits 38 2 7 [6] (extendBits 38 2 6 [] (initBits 38 2))) 8 4 = true := by
  decide +kernel

/-- The children `12` to `37` below `[7, 6]` at order 38 and target 2. -/
theorem block38_2_6_7_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [7, 6]
    (extendBits 38 2 7 [6] (extendBits 38 2 6 [] (initBits 38 2))) 12 26 = true := by
  decide +kernel

/-- The search below `[7, 6]` at order 38 and target 2. -/
theorem search38_2_6_7 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 8
    [7, 6]
    (extendBits 38 2 7 [6] (extendBits 38 2 6 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 26
    (block38_2_6_7_from8)
    (block38_2_6_7_from12))

/-- The children `9` to `22` below `[8, 6]` at order 38 and target 2. -/
theorem block38_2_6_8_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 6]
    (extendBits 38 2 8 [6] (extendBits 38 2 6 [] (initBits 38 2))) 9 14 = true := by
  decide +kernel

/-- The children `23` to `37` below `[8, 6]` at order 38 and target 2. -/
theorem block38_2_6_8_from23 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 6]
    (extendBits 38 2 8 [6] (extendBits 38 2 6 [] (initBits 38 2))) 23 15 = true := by
  decide +kernel

/-- The search below `[8, 6]` at order 38 and target 2. -/
theorem search38_2_6_8 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 9
    [8, 6]
    (extendBits 38 2 8 [6] (extendBits 38 2 6 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 14 15
    (block38_2_6_8_from9)
    (block38_2_6_8_from23))

/-- The children `9` to `9` below `[6]` at order 38 and target 2. -/
theorem block38_2_6_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [6]
    (extendBits 38 2 6 [] (initBits 38 2)) 9 1 = true := by
  decide +kernel

/-- The children `10` to `10` below `[6]` at order 38 and target 2. -/
theorem block38_2_6_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [6]
    (extendBits 38 2 6 [] (initBits 38 2)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `12` below `[6]` at order 38 and target 2. -/
theorem block38_2_6_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [6]
    (extendBits 38 2 6 [] (initBits 38 2)) 11 2 = true := by
  decide +kernel

/-- The children `13` to `14` below `[6]` at order 38 and target 2. -/
theorem block38_2_6_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [6]
    (extendBits 38 2 6 [] (initBits 38 2)) 13 2 = true := by
  decide +kernel

/-- The children `15` to `37` below `[6]` at order 38 and target 2. -/
theorem block38_2_6_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [6]
    (extendBits 38 2 6 [] (initBits 38 2)) 15 23 = true := by
  decide +kernel

/-- The search below `[6]` at order 38 and target 2. -/
theorem search38_2_6 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 7
    [6]
    (extendBits 38 2 6 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 30
    (childrenFrom_one search38_2_6_7)
    (childrenFrom_split 1 29
    (childrenFrom_one search38_2_6_8)
    (childrenFrom_split 1 28
    (block38_2_6_from9)
    (childrenFrom_split 1 27
    (block38_2_6_from10)
    (childrenFrom_split 2 25
    (block38_2_6_from11)
    (childrenFrom_split 2 23
    (block38_2_6_from13)
    (block38_2_6_from15)))))))

/-- The children `9` to `12` below `[8, 7]` at order 38 and target 2. -/
theorem block38_2_7_8_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 7]
    (extendBits 38 2 8 [7] (extendBits 38 2 7 [] (initBits 38 2))) 9 4 = true := by
  decide +kernel

/-- The children `13` to `37` below `[8, 7]` at order 38 and target 2. -/
theorem block38_2_7_8_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [8, 7]
    (extendBits 38 2 8 [7] (extendBits 38 2 7 [] (initBits 38 2))) 13 25 = true := by
  decide +kernel

/-- The search below `[8, 7]` at order 38 and target 2. -/
theorem search38_2_7_8 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 9
    [8, 7]
    (extendBits 38 2 8 [7] (extendBits 38 2 7 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 25
    (block38_2_7_8_from9)
    (block38_2_7_8_from13))

/-- The children `10` to `11` below `[9, 7]` at order 38 and target 2. -/
theorem block38_2_7_9_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 7]
    (extendBits 38 2 9 [7] (extendBits 38 2 7 [] (initBits 38 2))) 10 2 = true := by
  decide +kernel

/-- The children `12` to `16` below `[9, 7]` at order 38 and target 2. -/
theorem block38_2_7_9_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 7]
    (extendBits 38 2 9 [7] (extendBits 38 2 7 [] (initBits 38 2))) 12 5 = true := by
  decide +kernel

/-- The children `17` to `37` below `[9, 7]` at order 38 and target 2. -/
theorem block38_2_7_9_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [9, 7]
    (extendBits 38 2 9 [7] (extendBits 38 2 7 [] (initBits 38 2))) 17 21 = true := by
  decide +kernel

/-- The search below `[9, 7]` at order 38 and target 2. -/
theorem search38_2_7_9 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 10
    [9, 7]
    (extendBits 38 2 9 [7] (extendBits 38 2 7 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 26
    (block38_2_7_9_from10)
    (childrenFrom_split 5 21
    (block38_2_7_9_from12)
    (block38_2_7_9_from17)))

/-- The children `11` to `16` below `[10, 7]` at order 38 and target 2. -/
theorem block38_2_7_10_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 7]
    (extendBits 38 2 10 [7] (extendBits 38 2 7 [] (initBits 38 2))) 11 6 = true := by
  decide +kernel

/-- The children `17` to `37` below `[10, 7]` at order 38 and target 2. -/
theorem block38_2_7_10_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 7]
    (extendBits 38 2 10 [7] (extendBits 38 2 7 [] (initBits 38 2))) 17 21 = true := by
  decide +kernel

/-- The search below `[10, 7]` at order 38 and target 2. -/
theorem search38_2_7_10 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 11
    [10, 7]
    (extendBits 38 2 10 [7] (extendBits 38 2 7 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 6 21
    (block38_2_7_10_from11)
    (block38_2_7_10_from17))

/-- The children `12` to `16` below `[11, 7]` at order 38 and target 2. -/
theorem block38_2_7_11_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [11, 7]
    (extendBits 38 2 11 [7] (extendBits 38 2 7 [] (initBits 38 2))) 12 5 = true := by
  decide +kernel

/-- The children `17` to `37` below `[11, 7]` at order 38 and target 2. -/
theorem block38_2_7_11_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [11, 7]
    (extendBits 38 2 11 [7] (extendBits 38 2 7 [] (initBits 38 2))) 17 21 = true := by
  decide +kernel

/-- The search below `[11, 7]` at order 38 and target 2. -/
theorem search38_2_7_11 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 12
    [11, 7]
    (extendBits 38 2 11 [7] (extendBits 38 2 7 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 21
    (block38_2_7_11_from12)
    (block38_2_7_11_from17))

/-- The children `14` to `23` below `[13, 7]` at order 38 and target 2. -/
theorem block38_2_7_13_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [13, 7]
    (extendBits 38 2 13 [7] (extendBits 38 2 7 [] (initBits 38 2))) 14 10 = true := by
  decide +kernel

/-- The children `24` to `37` below `[13, 7]` at order 38 and target 2. -/
theorem block38_2_7_13_from24 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [13, 7]
    (extendBits 38 2 13 [7] (extendBits 38 2 7 [] (initBits 38 2))) 24 14 = true := by
  decide +kernel

/-- The search below `[13, 7]` at order 38 and target 2. -/
theorem search38_2_7_13 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 14
    [13, 7]
    (extendBits 38 2 13 [7] (extendBits 38 2 7 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 10 14
    (block38_2_7_13_from14)
    (block38_2_7_13_from24))

/-- The children `12` to `12` below `[7]` at order 38 and target 2. -/
theorem block38_2_7_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [7]
    (extendBits 38 2 7 [] (initBits 38 2)) 12 1 = true := by
  decide +kernel

/-- The children `14` to `14` below `[7]` at order 38 and target 2. -/
theorem block38_2_7_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [7]
    (extendBits 38 2 7 [] (initBits 38 2)) 14 1 = true := by
  decide +kernel

/-- The children `15` to `16` below `[7]` at order 38 and target 2. -/
theorem block38_2_7_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [7]
    (extendBits 38 2 7 [] (initBits 38 2)) 15 2 = true := by
  decide +kernel

/-- The children `17` to `21` below `[7]` at order 38 and target 2. -/
theorem block38_2_7_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [7]
    (extendBits 38 2 7 [] (initBits 38 2)) 17 5 = true := by
  decide +kernel

/-- The children `22` to `37` below `[7]` at order 38 and target 2. -/
theorem block38_2_7_from22 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [7]
    (extendBits 38 2 7 [] (initBits 38 2)) 22 16 = true := by
  decide +kernel

/-- The search below `[7]` at order 38 and target 2. -/
theorem search38_2_7 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 8
    [7]
    (extendBits 38 2 7 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 29
    (childrenFrom_one search38_2_7_8)
    (childrenFrom_split 1 28
    (childrenFrom_one search38_2_7_9)
    (childrenFrom_split 1 27
    (childrenFrom_one search38_2_7_10)
    (childrenFrom_split 1 26
    (childrenFrom_one search38_2_7_11)
    (childrenFrom_split 1 25
    (block38_2_7_from12)
    (childrenFrom_split 1 24
    (childrenFrom_one search38_2_7_13)
    (childrenFrom_split 1 23
    (block38_2_7_from14)
    (childrenFrom_split 2 21
    (block38_2_7_from15)
    (childrenFrom_split 5 16
    (block38_2_7_from17)
    (block38_2_7_from22))))))))))

/-- The children `9` to `9` below `[8]` at order 38 and target 2. -/
theorem block38_2_8_from9 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [8]
    (extendBits 38 2 8 [] (initBits 38 2)) 9 1 = true := by
  decide +kernel

/-- The children `10` to `10` below `[8]` at order 38 and target 2. -/
theorem block38_2_8_from10 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [8]
    (extendBits 38 2 8 [] (initBits 38 2)) 10 1 = true := by
  decide +kernel

/-- The children `11` to `11` below `[8]` at order 38 and target 2. -/
theorem block38_2_8_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [8]
    (extendBits 38 2 8 [] (initBits 38 2)) 11 1 = true := by
  decide +kernel

/-- The children `12` to `13` below `[8]` at order 38 and target 2. -/
theorem block38_2_8_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [8]
    (extendBits 38 2 8 [] (initBits 38 2)) 12 2 = true := by
  decide +kernel

/-- The children `14` to `17` below `[8]` at order 38 and target 2. -/
theorem block38_2_8_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [8]
    (extendBits 38 2 8 [] (initBits 38 2)) 14 4 = true := by
  decide +kernel

/-- The children `18` to `37` below `[8]` at order 38 and target 2. -/
theorem block38_2_8_from18 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [8]
    (extendBits 38 2 8 [] (initBits 38 2)) 18 20 = true := by
  decide +kernel

/-- The search below `[8]` at order 38 and target 2. -/
theorem search38_2_8 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 9
    [8]
    (extendBits 38 2 8 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 28
    (block38_2_8_from9)
    (childrenFrom_split 1 27
    (block38_2_8_from10)
    (childrenFrom_split 1 26
    (block38_2_8_from11)
    (childrenFrom_split 2 24
    (block38_2_8_from12)
    (childrenFrom_split 4 20
    (block38_2_8_from14)
    (block38_2_8_from18))))))

/-- The children `11` to `22` below `[10, 9]` at order 38 and target 2. -/
theorem block38_2_9_10_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 9]
    (extendBits 38 2 10 [9] (extendBits 38 2 9 [] (initBits 38 2))) 11 12 = true := by
  decide +kernel

/-- The children `23` to `37` below `[10, 9]` at order 38 and target 2. -/
theorem block38_2_9_10_from23 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [10, 9]
    (extendBits 38 2 10 [9] (extendBits 38 2 9 [] (initBits 38 2))) 23 15 = true := by
  decide +kernel

/-- The search below `[10, 9]` at order 38 and target 2. -/
theorem search38_2_9_10 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 11
    [10, 9]
    (extendBits 38 2 10 [9] (extendBits 38 2 9 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 12 15
    (block38_2_9_10_from11)
    (block38_2_9_10_from23))

/-- The children `12` to `16` below `[11, 9]` at order 38 and target 2. -/
theorem block38_2_9_11_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [11, 9]
    (extendBits 38 2 11 [9] (extendBits 38 2 9 [] (initBits 38 2))) 12 5 = true := by
  decide +kernel

/-- The children `17` to `37` below `[11, 9]` at order 38 and target 2. -/
theorem block38_2_9_11_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 9 [11, 9]
    (extendBits 38 2 11 [9] (extendBits 38 2 9 [] (initBits 38 2))) 17 21 = true := by
  decide +kernel

/-- The search below `[11, 9]` at order 38 and target 2. -/
theorem search38_2_9_11 :
    tripleSearch 38 2 (compositeLeaf 38 2) 10 12
    [11, 9]
    (extendBits 38 2 11 [9] (extendBits 38 2 9 [] (initBits 38 2))) = true :=
  tripleSearch_of_children
    (childrenFrom_split 5 21
    (block38_2_9_11_from12)
    (block38_2_9_11_from17))

/-- The children `12` to `12` below `[9]` at order 38 and target 2. -/
theorem block38_2_9_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [9]
    (extendBits 38 2 9 [] (initBits 38 2)) 12 1 = true := by
  decide +kernel

/-- The children `13` to `13` below `[9]` at order 38 and target 2. -/
theorem block38_2_9_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [9]
    (extendBits 38 2 9 [] (initBits 38 2)) 13 1 = true := by
  decide +kernel

/-- The children `14` to `14` below `[9]` at order 38 and target 2. -/
theorem block38_2_9_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [9]
    (extendBits 38 2 9 [] (initBits 38 2)) 14 1 = true := by
  decide +kernel

/-- The children `15` to `16` below `[9]` at order 38 and target 2. -/
theorem block38_2_9_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [9]
    (extendBits 38 2 9 [] (initBits 38 2)) 15 2 = true := by
  decide +kernel

/-- The children `17` to `27` below `[9]` at order 38 and target 2. -/
theorem block38_2_9_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [9]
    (extendBits 38 2 9 [] (initBits 38 2)) 17 11 = true := by
  decide +kernel

/-- The children `28` to `37` below `[9]` at order 38 and target 2. -/
theorem block38_2_9_from28 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [9]
    (extendBits 38 2 9 [] (initBits 38 2)) 28 10 = true := by
  decide +kernel

/-- The search below `[9]` at order 38 and target 2. -/
theorem search38_2_9 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 10
    [9]
    (extendBits 38 2 9 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 27
    (childrenFrom_one search38_2_9_10)
    (childrenFrom_split 1 26
    (childrenFrom_one search38_2_9_11)
    (childrenFrom_split 1 25
    (block38_2_9_from12)
    (childrenFrom_split 1 24
    (block38_2_9_from13)
    (childrenFrom_split 1 23
    (block38_2_9_from14)
    (childrenFrom_split 2 21
    (block38_2_9_from15)
    (childrenFrom_split 11 10
    (block38_2_9_from17)
    (block38_2_9_from28))))))))

/-- The children `11` to `11` below `[10]` at order 38 and target 2. -/
theorem block38_2_10_from11 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [10]
    (extendBits 38 2 10 [] (initBits 38 2)) 11 1 = true := by
  decide +kernel

/-- The children `12` to `13` below `[10]` at order 38 and target 2. -/
theorem block38_2_10_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [10]
    (extendBits 38 2 10 [] (initBits 38 2)) 12 2 = true := by
  decide +kernel

/-- The children `14` to `16` below `[10]` at order 38 and target 2. -/
theorem block38_2_10_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [10]
    (extendBits 38 2 10 [] (initBits 38 2)) 14 3 = true := by
  decide +kernel

/-- The children `17` to `37` below `[10]` at order 38 and target 2. -/
theorem block38_2_10_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [10]
    (extendBits 38 2 10 [] (initBits 38 2)) 17 21 = true := by
  decide +kernel

/-- The search below `[10]` at order 38 and target 2. -/
theorem search38_2_10 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 11
    [10]
    (extendBits 38 2 10 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 26
    (block38_2_10_from11)
    (childrenFrom_split 2 24
    (block38_2_10_from12)
    (childrenFrom_split 3 21
    (block38_2_10_from14)
    (block38_2_10_from17))))

/-- The children `12` to `12` below `[11]` at order 38 and target 2. -/
theorem block38_2_11_from12 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [11]
    (extendBits 38 2 11 [] (initBits 38 2)) 12 1 = true := by
  decide +kernel

/-- The children `13` to `13` below `[11]` at order 38 and target 2. -/
theorem block38_2_11_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [11]
    (extendBits 38 2 11 [] (initBits 38 2)) 13 1 = true := by
  decide +kernel

/-- The children `14` to `14` below `[11]` at order 38 and target 2. -/
theorem block38_2_11_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [11]
    (extendBits 38 2 11 [] (initBits 38 2)) 14 1 = true := by
  decide +kernel

/-- The children `15` to `16` below `[11]` at order 38 and target 2. -/
theorem block38_2_11_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [11]
    (extendBits 38 2 11 [] (initBits 38 2)) 15 2 = true := by
  decide +kernel

/-- The children `17` to `37` below `[11]` at order 38 and target 2. -/
theorem block38_2_11_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [11]
    (extendBits 38 2 11 [] (initBits 38 2)) 17 21 = true := by
  decide +kernel

/-- The search below `[11]` at order 38 and target 2. -/
theorem search38_2_11 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 12
    [11]
    (extendBits 38 2 11 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 25
    (block38_2_11_from12)
    (childrenFrom_split 1 24
    (block38_2_11_from13)
    (childrenFrom_split 1 23
    (block38_2_11_from14)
    (childrenFrom_split 2 21
    (block38_2_11_from15)
    (block38_2_11_from17)))))

/-- The children `13` to `16` below `[12]` at order 38 and target 2. -/
theorem block38_2_12_from13 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [12]
    (extendBits 38 2 12 [] (initBits 38 2)) 13 4 = true := by
  decide +kernel

/-- The children `17` to `37` below `[12]` at order 38 and target 2. -/
theorem block38_2_12_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [12]
    (extendBits 38 2 12 [] (initBits 38 2)) 17 21 = true := by
  decide +kernel

/-- The search below `[12]` at order 38 and target 2. -/
theorem search38_2_12 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 13
    [12]
    (extendBits 38 2 12 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 4 21
    (block38_2_12_from13)
    (block38_2_12_from17))

/-- The children `14` to `15` below `[13]` at order 38 and target 2. -/
theorem block38_2_13_from14 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [13]
    (extendBits 38 2 13 [] (initBits 38 2)) 14 2 = true := by
  decide +kernel

/-- The children `16` to `18` below `[13]` at order 38 and target 2. -/
theorem block38_2_13_from16 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [13]
    (extendBits 38 2 13 [] (initBits 38 2)) 16 3 = true := by
  decide +kernel

/-- The children `19` to `37` below `[13]` at order 38 and target 2. -/
theorem block38_2_13_from19 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [13]
    (extendBits 38 2 13 [] (initBits 38 2)) 19 19 = true := by
  decide +kernel

/-- The search below `[13]` at order 38 and target 2. -/
theorem search38_2_13 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 14
    [13]
    (extendBits 38 2 13 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 22
    (block38_2_13_from14)
    (childrenFrom_split 3 19
    (block38_2_13_from16)
    (block38_2_13_from19)))

/-- The children `15` to `15` below `[14]` at order 38 and target 2. -/
theorem block38_2_14_from15 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [14]
    (extendBits 38 2 14 [] (initBits 38 2)) 15 1 = true := by
  decide +kernel

/-- The children `16` to `18` below `[14]` at order 38 and target 2. -/
theorem block38_2_14_from16 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [14]
    (extendBits 38 2 14 [] (initBits 38 2)) 16 3 = true := by
  decide +kernel

/-- The children `19` to `37` below `[14]` at order 38 and target 2. -/
theorem block38_2_14_from19 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [14]
    (extendBits 38 2 14 [] (initBits 38 2)) 19 19 = true := by
  decide +kernel

/-- The search below `[14]` at order 38 and target 2. -/
theorem search38_2_14 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 15
    [14]
    (extendBits 38 2 14 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 1 22
    (block38_2_14_from15)
    (childrenFrom_split 3 19
    (block38_2_14_from16)
    (block38_2_14_from19)))

/-- The children `16` to `17` below `[15]` at order 38 and target 2. -/
theorem block38_2_15_from16 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [15]
    (extendBits 38 2 15 [] (initBits 38 2)) 16 2 = true := by
  decide +kernel

/-- The children `18` to `37` below `[15]` at order 38 and target 2. -/
theorem block38_2_15_from18 :
    childrenFrom 38 2 (compositeLeaf 38 2) 10 [15]
    (extendBits 38 2 15 [] (initBits 38 2)) 18 20 = true := by
  decide +kernel

/-- The search below `[15]` at order 38 and target 2. -/
theorem search38_2_15 :
    tripleSearch 38 2 (compositeLeaf 38 2) 11 16
    [15]
    (extendBits 38 2 15 [] (initBits 38 2)) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 20
    (block38_2_15_from16)
    (block38_2_15_from18))

/-- The children `1` to `2` below `[]` at order 38 and target 2. -/
theorem block38_2_from1 :
    childrenFrom 38 2 (compositeLeaf 38 2) 11 []
    (initBits 38 2) 1 2 = true := by
  decide +kernel

/-- The children `16` to `16` below `[]` at order 38 and target 2. -/
theorem block38_2_from16 :
    childrenFrom 38 2 (compositeLeaf 38 2) 11 []
    (initBits 38 2) 16 1 = true := by
  decide +kernel

/-- The children `17` to `17` below `[]` at order 38 and target 2. -/
theorem block38_2_from17 :
    childrenFrom 38 2 (compositeLeaf 38 2) 11 []
    (initBits 38 2) 17 1 = true := by
  decide +kernel

/-- The children `18` to `20` below `[]` at order 38 and target 2. -/
theorem block38_2_from18 :
    childrenFrom 38 2 (compositeLeaf 38 2) 11 []
    (initBits 38 2) 18 3 = true := by
  decide +kernel

/-- The children `21` to `24` below `[]` at order 38 and target 2. -/
theorem block38_2_from21 :
    childrenFrom 38 2 (compositeLeaf 38 2) 11 []
    (initBits 38 2) 21 4 = true := by
  decide +kernel

/-- The children `25` to `37` below `[]` at order 38 and target 2. -/
theorem block38_2_from25 :
    childrenFrom 38 2 (compositeLeaf 38 2) 11 []
    (initBits 38 2) 25 13 = true := by
  decide +kernel

/-- The search below `[]` at order 38 and target 2. -/
theorem search38_2 :
    tripleSearch 38 2 (compositeLeaf 38 2) 12 1
    []
    (initBits 38 2) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 35
    (block38_2_from1)
    (childrenFrom_split 1 34
    (childrenFrom_one search38_2_3)
    (childrenFrom_split 1 33
    (childrenFrom_one search38_2_4)
    (childrenFrom_split 1 32
    (childrenFrom_one search38_2_5)
    (childrenFrom_split 1 31
    (childrenFrom_one search38_2_6)
    (childrenFrom_split 1 30
    (childrenFrom_one search38_2_7)
    (childrenFrom_split 1 29
    (childrenFrom_one search38_2_8)
    (childrenFrom_split 1 28
    (childrenFrom_one search38_2_9)
    (childrenFrom_split 1 27
    (childrenFrom_one search38_2_10)
    (childrenFrom_split 1 26
    (childrenFrom_one search38_2_11)
    (childrenFrom_split 1 25
    (childrenFrom_one search38_2_12)
    (childrenFrom_split 1 24
    (childrenFrom_one search38_2_13)
    (childrenFrom_split 1 23
    (childrenFrom_one search38_2_14)
    (childrenFrom_split 1 22
    (childrenFrom_one search38_2_15)
    (childrenFrom_split 1 21
    (block38_2_from16)
    (childrenFrom_split 1 20
    (block38_2_from17)
    (childrenFrom_split 3 17
    (block38_2_from18)
    (childrenFrom_split 4 13
    (block38_2_from21)
    (block38_2_from25)))))))))))))))))))

/-- Every core of order 38 omitting 2 is periodic or a unit image of a key. -/
theorem coreSearch38_2 : coreSearch 38 2 12 = true :=
  search38_2

end Erdos361.Certificates.T6TripledWidths
