module

public import Erdos361.Certificates.Row26Doubled.Ordinary

/-! # Row 26 doubled gate: the ordinary census (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Doubled

/-- The census at the orders 23 through 101. -/
theorem ordinary_ok_0 : List.all
    [23, 29, 31, 37, 39, 41, 43, 47, 49, 51, 53, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 79, 81,
    83, 85, 87, 89, 91, 93, 95, 97, 99, 101]
    checkOrder = true := by
  decide +kernel

/-- The census at the orders 103 through 171. -/
theorem ordinary_ok_1 : List.all
    [103, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139,
    141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 167, 169, 171]
    checkOrder = true := by
  decide +kernel

/-- The census at the orders 173 through 239. -/
theorem ordinary_ok_2 : List.all
    [173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193, 195, 197, 199, 201, 203, 205, 207,
    209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 233, 235, 237, 239]
    checkOrder = true := by
  decide +kernel

/-- The census at the orders 241 through 299. -/
theorem ordinary_ok_3 : List.all
    [241, 243, 245, 247, 249, 251, 253, 255, 257, 259, 261, 263, 265, 267, 269, 271, 273, 275,
    277, 279, 281, 283, 285, 287, 289, 291, 293, 295, 297, 299]
    checkOrder = true := by
  decide +kernel

/-- The census holds at every ordinary order. -/
theorem ordinary_ok : ∀ e ∈ ordinaryOrders, checkOrder e = true := by
  have hsplit : ordinaryOrders =
      [23, 29, 31, 37, 39, 41, 43, 47, 49, 51, 53, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 79, 81,
      83, 85, 87, 89, 91, 93, 95, 97, 99, 101] ++
      [103, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139,
      141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 167, 169, 171] ++
      [173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193, 195, 197, 199, 201, 203, 205, 207,
      209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 233, 235, 237, 239] ++
      [241, 243, 245, 247, 249, 251, 253, 255, 257, 259, 261, 263, 265, 267, 269, 271, 273, 275,
      277, 279, 281, 283, 285, 287, 289, 291, 293, 295, 297, 299] := by
    decide +kernel
  apply List.all_eq_true.mp
  rw [hsplit]
  simp only [List.all_append, Bool.and_self,
    ordinary_ok_0, ordinary_ok_1, ordinary_ok_2, ordinary_ok_3]

end Erdos361.Certificates.Row26Doubled
