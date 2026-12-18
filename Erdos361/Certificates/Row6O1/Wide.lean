module

public import Erdos361.Certificates.Row6O1.Rows

/-! # The row 6 O1 cases with step at least 8

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row6O1

/-- A wide case. -/
def wide_0 : Case :=
  { kind := .wide, lo := ⟨783, 9999⟩, hi := ⟨79, 999⟩,
    p0 := ⟨0, 0⟩, rows := rows_00, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨34799, 74087⟩, ⟨0, 0⟩] }

/-- A wide case. -/
def wide_1 : Case :=
  { kind := .wide, lo := ⟨79, 999⟩, hi := ⟨2, 24⟩,
    p0 := ⟨0, 0⟩, rows := rows_01, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] }

/-- A wide case. -/
def wide_2 : Case :=
  { kind := .wide, lo := ⟨2, 24⟩, hi := ⟨81, 999⟩,
    p0 := ⟨0, 0⟩, rows := rows_02, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] }

/-- A wide case. -/
def wide_3 : Case :=
  { kind := .wide, lo := ⟨81, 999⟩, hi := ⟨15907, 195999⟩,
    p0 := ⟨0, 0⟩, rows := rows_03, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] }

/-- A wide case. -/
def wide_4 : Case :=
  { kind := .wide, lo := ⟨15907, 195999⟩, hi := ⟨7969, 97999⟩,
    p0 := ⟨0, 0⟩, rows := rows_04, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] }

/-- A wide case. -/
def wide_5 : Case :=
  { kind := .wide, lo := ⟨7969, 97999⟩, hi := ⟨15969, 195999⟩,
    p0 := ⟨0, 0⟩, rows := rows_05, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨47, 1487⟩, ⟨0, 0⟩] }

/-- A wide case. -/
def wide_6 : Case :=
  { kind := .wide, lo := ⟨15969, 195999⟩, hi := ⟨4, 48⟩,
    p0 := ⟨0, 0⟩, rows := rows_06, mu := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩,
    lam := [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] }

/-- The wide cases cover O1. -/
theorem wide_ok :
    wideCovers ⟨783, 9999⟩ ⟨4, 48⟩ [wide_0, wide_1, wide_2, wide_3, wide_4, wide_5, wide_6] = true := by
  decide +kernel

end Erdos361.Certificates.Row6O1
