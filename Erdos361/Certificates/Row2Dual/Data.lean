module

public import Erdos361.Certificates.Row2Dual.Cells0
public import Erdos361.Certificates.Row2Dual.Cells1
public import Erdos361.Certificates.Row2Dual.Cells2
public import Erdos361.Certificates.Row2Dual.Cells3
public import Erdos361.Certificates.Row2Dual.Cells4
public import Erdos361.Certificates.Row2Dual.Cells5
public import Erdos361.Certificates.Row2Dual.Cells6
public import Erdos361.Certificates.Row2Dual.Cells7

/-! # Closed scale cover of the Row 2 fixed duals

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Row2.Dual

open Erdos361.Row20.Joint

/-- All checked fixed dual cells. -/
def cells : List Cell :=
  cells0 ++ cells1 ++ cells2 ++ cells3 ++ cells4 ++ cells5 ++ cells6 ++ cells7

/-- Every fixed dual cell passes. -/
theorem cells_ok : cells.all fixedCellOK = true := by
  simp [cells, List.all_append, cells0_ok, cells1_ok, cells2_ok, cells3_ok, cells4_ok, cells5_ok, cells6_ok, cells7_ok]

/-- A single cutoff slab suffices for the fixed duals. -/
def slab : Slab := ⟨⟨921, 3079⟩, ⟨921, 3079⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118]⟩

/-- The selected cells cover the whole closed minimum-scale interval. -/
theorem slab_ok : slabOK cells slab = true := by decide +kernel

end Erdos361.Row2.Dual
