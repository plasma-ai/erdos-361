module

public import Erdos361.Certificates.T6TripledWidths.TripleSearch

/-! # Search coverage of the tripled cores at orders 13, 17, 23, 29

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The search below `[]` at order 13 and target 1. -/
theorem search13_1 :
    tripleSearch 13 1 (compositeLeaf 13 1) 3 1
    []
    (initBits 13 1) = true := by
  decide +kernel

/-- Every core of order 13 omitting 1 is periodic or a unit image of a key. -/
theorem coreSearch13_1 : coreSearch 13 1 3 = true :=
  search13_1

/-- The search below `[]` at order 17 and target 1. -/
theorem search17_1 :
    tripleSearch 17 1 (compositeLeaf 17 1) 5 1
    []
    (initBits 17 1) = true := by
  decide +kernel

/-- Every core of order 17 omitting 1 is periodic or a unit image of a key. -/
theorem coreSearch17_1 : coreSearch 17 1 5 = true :=
  search17_1

/-- The search below `[]` at order 23 and target 1. -/
theorem search23_1 :
    tripleSearch 23 1 (compositeLeaf 23 1) 7 1
    []
    (initBits 23 1) = true := by
  decide +kernel

/-- Every core of order 23 omitting 1 is periodic or a unit image of a key. -/
theorem coreSearch23_1 : coreSearch 23 1 7 = true :=
  search23_1

/-- The children `1` to `2` below `[]` at order 29 and target 1. -/
theorem block29_1_from1 :
    childrenFrom 29 1 (compositeLeaf 29 1) 8 []
    (initBits 29 1) 1 2 = true := by
  decide +kernel

/-- The children `3` to `3` below `[]` at order 29 and target 1. -/
theorem block29_1_from3 :
    childrenFrom 29 1 (compositeLeaf 29 1) 8 []
    (initBits 29 1) 3 1 = true := by
  decide +kernel

/-- The children `4` to `5` below `[]` at order 29 and target 1. -/
theorem block29_1_from4 :
    childrenFrom 29 1 (compositeLeaf 29 1) 8 []
    (initBits 29 1) 4 2 = true := by
  decide +kernel

/-- The children `6` to `8` below `[]` at order 29 and target 1. -/
theorem block29_1_from6 :
    childrenFrom 29 1 (compositeLeaf 29 1) 8 []
    (initBits 29 1) 6 3 = true := by
  decide +kernel

/-- The children `9` to `19` below `[]` at order 29 and target 1. -/
theorem block29_1_from9 :
    childrenFrom 29 1 (compositeLeaf 29 1) 8 []
    (initBits 29 1) 9 11 = true := by
  decide +kernel

/-- The children `20` to `28` below `[]` at order 29 and target 1. -/
theorem block29_1_from20 :
    childrenFrom 29 1 (compositeLeaf 29 1) 8 []
    (initBits 29 1) 20 9 = true := by
  decide +kernel

/-- The search below `[]` at order 29 and target 1. -/
theorem search29_1 :
    tripleSearch 29 1 (compositeLeaf 29 1) 9 1
    []
    (initBits 29 1) = true :=
  tripleSearch_of_children
    (childrenFrom_split 2 26
    (block29_1_from1)
    (childrenFrom_split 1 25
    (block29_1_from3)
    (childrenFrom_split 2 23
    (block29_1_from4)
    (childrenFrom_split 3 20
    (block29_1_from6)
    (childrenFrom_split 11 9
    (block29_1_from9)
    (block29_1_from20))))))

/-- Every core of order 29 omitting 1 is periodic or a unit image of a key. -/
theorem coreSearch29_1 : coreSearch 29 1 9 = true :=
  search29_1

end Erdos361.Certificates.T6TripledWidths
