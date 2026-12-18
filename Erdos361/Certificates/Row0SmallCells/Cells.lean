module

public import Erdos361.Certificates.Row0SmallCells.Cells0
public import Erdos361.Certificates.Row0SmallCells.Cells1
public import Erdos361.Certificates.Row0SmallCells.Cells2

/-!
# Small-scale cells from `1/250`

The list of all small-scale cells of row 0.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0SmallCells

/-- The cells of the certificate, from left to right. -/
def cells : List Cell := [cell000, cell001, cell002, cell003, cell004, cell005, cell006, cell007,
    cell008, cell009, cell010, cell011, cell012, cell013, cell014, cell015, cell016, cell017,
    cell018, cell019, cell020, cell021, cell022, cell023, cell024, cell025, cell026, cell027,
    cell028, cell029, cell030, cell031, cell032, cell033, cell034, cell035, cell036, cell037,
    cell038, cell039, cell040, cell041, cell042, cell043, cell044, cell045, cell046, cell047,
    cell048, cell049, cell050, cell051, cell052, cell053, cell054, cell055, cell056, cell057,
    cell058, cell059, cell060, cell061, cell062, cell063, cell064, cell065, cell066, cell067,
    cell068, cell069, cell070, cell071, cell072, cell073, cell074, cell075, cell076, cell077,
    cell078, cell079, cell080, cell081, cell082, cell083, cell084, cell085, cell086, cell087,
    cell088, cell089, cell090, cell091, cell092, cell093, cell094, cell095, cell096, cell097,
    cell098, cell099, cell100, cell101, cell102, cell103, cell104, cell105, cell106, cell107,
    cell108, cell109, cell110]

/-- Every cell passes the checker. -/
theorem cells_ok : cells.all (checkCell capTable) = true := by
  simp only [cells, List.all_cons, List.all_nil, cell000_ok, cell001_ok, cell002_ok, cell003_ok,
    cell004_ok, cell005_ok, cell006_ok, cell007_ok, cell008_ok, cell009_ok, cell010_ok, cell011_ok,
    cell012_ok, cell013_ok, cell014_ok, cell015_ok, cell016_ok, cell017_ok, cell018_ok, cell019_ok,
    cell020_ok, cell021_ok, cell022_ok, cell023_ok, cell024_ok, cell025_ok, cell026_ok, cell027_ok,
    cell028_ok, cell029_ok, cell030_ok, cell031_ok, cell032_ok, cell033_ok, cell034_ok, cell035_ok,
    cell036_ok, cell037_ok, cell038_ok, cell039_ok, cell040_ok, cell041_ok, cell042_ok, cell043_ok,
    cell044_ok, cell045_ok, cell046_ok, cell047_ok, cell048_ok, cell049_ok, cell050_ok, cell051_ok,
    cell052_ok, cell053_ok, cell054_ok, cell055_ok, cell056_ok, cell057_ok, cell058_ok, cell059_ok,
    cell060_ok, cell061_ok, cell062_ok, cell063_ok, cell064_ok, cell065_ok, cell066_ok, cell067_ok,
    cell068_ok, cell069_ok, cell070_ok, cell071_ok, cell072_ok, cell073_ok, cell074_ok, cell075_ok,
    cell076_ok, cell077_ok, cell078_ok, cell079_ok, cell080_ok, cell081_ok, cell082_ok, cell083_ok,
    cell084_ok, cell085_ok, cell086_ok, cell087_ok, cell088_ok, cell089_ok, cell090_ok, cell091_ok,
    cell092_ok, cell093_ok, cell094_ok, cell095_ok, cell096_ok, cell097_ok, cell098_ok, cell099_ok,
    cell100_ok, cell101_ok, cell102_ok, cell103_ok, cell104_ok, cell105_ok, cell106_ok, cell107_ok,
    cell108_ok, cell109_ok, cell110_ok, Bool.and_true]

/-- The cells tile `[1/250, 11/1000]`. -/
theorem cells_chain : chainOK (1, 250) cells (11, 1000) = true := by
  decide +kernel
end Erdos361.Certificates.Row0SmallCells
