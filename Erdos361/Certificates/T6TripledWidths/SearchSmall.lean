module

public import Erdos361.Certificates.T6TripledWidths.TripleSearch

/-! # Search coverage of the tripled cores at orders 16, 18, 24, 26

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The search below `[]` at order 16 and target 4. -/
theorem search16_4 :
    tripleSearch 16 4 (compositeLeaf 16 4) 4 1
    []
    (initBits 16 4) = true := by
  decide +kernel

/-- Every core of order 16 omitting 4 is periodic or a unit image of a key. -/
theorem coreSearch16_4 : coreSearch 16 4 4 = true :=
  search16_4

/-- The search below `[]` at order 16 and target 8. -/
theorem search16_8 :
    tripleSearch 16 8 (compositeLeaf 16 8) 4 1
    []
    (initBits 16 8) = true := by
  decide +kernel

/-- Every core of order 16 omitting 8 is periodic or a unit image of a key. -/
theorem coreSearch16_8 : coreSearch 16 8 4 = true :=
  search16_8

/-- The search below `[]` at order 18 and target 6. -/
theorem search18_6 :
    tripleSearch 18 6 (compositeLeaf 18 6) 5 1
    []
    (initBits 18 6) = true := by
  decide +kernel

/-- Every core of order 18 omitting 6 is periodic or a unit image of a key. -/
theorem coreSearch18_6 : coreSearch 18 6 5 = true :=
  search18_6

/-- The search below `[]` at order 24 and target 12. -/
theorem search24_12 :
    tripleSearch 24 12 (compositeLeaf 24 12) 7 1
    []
    (initBits 24 12) = true := by
  decide +kernel

/-- Every core of order 24 omitting 12 is periodic or a unit image of a key. -/
theorem coreSearch24_12 : coreSearch 24 12 7 = true :=
  search24_12

/-- The children `1` to `6` below `[]` at order 26 and target 2. -/
theorem block26_2_from1 :
    childrenFrom 26 2 (compositeLeaf 26 2) 7 []
    (initBits 26 2) 1 6 = true := by
  decide +kernel

/-- The children `7` to `25` below `[]` at order 26 and target 2. -/
theorem block26_2_from7 :
    childrenFrom 26 2 (compositeLeaf 26 2) 7 []
    (initBits 26 2) 7 19 = true := by
  decide +kernel

/-- The search below `[]` at order 26 and target 2. -/
theorem search26_2 :
    tripleSearch 26 2 (compositeLeaf 26 2) 8 1
    []
    (initBits 26 2) = true :=
  tripleSearch_of_children
    (childrenFrom_split 6 19
    (block26_2_from1)
    (block26_2_from7))

/-- Every core of order 26 omitting 2 is periodic or a unit image of a key. -/
theorem coreSearch26_2 : coreSearch 26 2 8 = true :=
  search26_2

end Erdos361.Certificates.T6TripledWidths
