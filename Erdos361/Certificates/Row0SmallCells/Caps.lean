module

public import Erdos361.Certificates.Row0SmallCells.Checker

/-!
# Rank table of the small-scale cells from `1/250`

`decide +kernel` checks `entryOK` for each entry of the row 0 rank table.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0SmallCells

/-- The ranks at `h = 4`, `k = 2`, inclusion count `1` and floor `8`. -/
def capEntry000 : CapEntry where
  h := 4
  k := 2
  inclusion := 1
  lower := 8
  skip := false
  best := NQ.ofFrac 16 15
  ranks := [10, 12, 18, 20, 20, 22, 26, 26, 28, 30, 32, 34, 40, 44, 46, 50]

/-- `capEntry000` is correct. -/
theorem capEntry000_ok : entryOK capEntry000 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 2`, inclusion count `2` and floor `8`. -/
def capEntry001 : CapEntry where
  h := 4
  k := 2
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 16 15
  ranks := [10, 10, 18, 20, 20, 22, 26, 26, 28, 30, 32, 34, 40, 44, 46, 50]

/-- `capEntry001` is correct. -/
theorem capEntry001_ok : entryOK capEntry001 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 2`, inclusion count `2` and floor `64`. -/
def capEntry002 : CapEntry where
  h := 4
  k := 2
  inclusion := 2
  lower := 64
  skip := false
  best := NQ.ofFrac 70 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry002` is correct. -/
theorem capEntry002_ok : entryOK capEntry002 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 3`, inclusion count `3` and floor `64`. -/
def capEntry003 : CapEntry where
  h := 4
  k := 3
  inclusion := 3
  lower := 64
  skip := false
  best := NQ.ofFrac 69 64
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry003` is correct. -/
theorem capEntry003_ok : entryOK capEntry003 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4`, inclusion count `1` and floor `8`. -/
def capEntry004 : CapEntry where
  h := 4
  k := 4
  inclusion := 1
  lower := 8
  skip := false
  best := NQ.ofFrac 9 8
  ranks := [12, 12, 20, 20, 20, 24, 28, 28, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry004` is correct. -/
theorem capEntry004_ok : entryOK capEntry004 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4`, inclusion count `2` and floor `8`. -/
def capEntry005 : CapEntry where
  h := 4
  k := 4
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 9 8
  ranks := [12, 12, 20, 20, 20, 24, 28, 28, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry005` is correct. -/
theorem capEntry005_ok : entryOK capEntry005 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4`, inclusion count `3` and floor `8`. -/
def capEntry006 : CapEntry where
  h := 4
  k := 4
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 9 8
  ranks := [12, 12, 20, 20, 20, 24, 28, 28, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry006` is correct. -/
theorem capEntry006_ok : entryOK capEntry006 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4`, inclusion count `4` and floor `8`. -/
def capEntry007 : CapEntry where
  h := 4
  k := 4
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 9 8
  ranks := [12, 12, 20, 20, 20, 24, 28, 28, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry007` is correct. -/
theorem capEntry007_ok : entryOK capEntry007 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4`, inclusion count `4` and floor `64`. -/
def capEntry008 : CapEntry where
  h := 4
  k := 4
  inclusion := 4
  lower := 64
  skip := false
  best := NQ.ofFrac 72 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry008` is correct. -/
theorem capEntry008_ok : entryOK capEntry008 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 5`, inclusion count `4` and floor `8`. -/
def capEntry009 : CapEntry where
  h := 4
  k := 5
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 41 34
  ranks := [13, 13, 21, 21, 25, 25, 30, 30, 30, 34, 34, 38, 42, 46, 50, 54]

/-- `capEntry009` is correct. -/
theorem capEntry009_ok : entryOK capEntry009 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 5`, inclusion count `5` and floor `8`. -/
def capEntry010 : CapEntry where
  h := 4
  k := 5
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 41 34
  ranks := [13, 13, 21, 21, 25, 25, 29, 29, 29, 34, 34, 38, 42, 46, 50, 54]

/-- `capEntry010` is correct. -/
theorem capEntry010_ok : entryOK capEntry010 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 5`, inclusion count `5` and floor `64`. -/
def capEntry011 : CapEntry where
  h := 4
  k := 5
  inclusion := 5
  lower := 64
  skip := false
  best := NQ.ofFrac 71 64
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry011` is correct. -/
theorem capEntry011_ok : entryOK capEntry011 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6`, inclusion count `1` and floor `8`. -/
def capEntry012 : CapEntry where
  h := 4
  k := 6
  inclusion := 1
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 24, 24, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry012` is correct. -/
theorem capEntry012_ok : entryOK capEntry012 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6`, inclusion count `2` and floor `8`. -/
def capEntry013 : CapEntry where
  h := 4
  k := 6
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 24, 24, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry013` is correct. -/
theorem capEntry013_ok : entryOK capEntry013 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6`, inclusion count `4` and floor `8`. -/
def capEntry014 : CapEntry where
  h := 4
  k := 6
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 22, 22, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry014` is correct. -/
theorem capEntry014_ok : entryOK capEntry014 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6`, inclusion count `5` and floor `8`. -/
def capEntry015 : CapEntry where
  h := 4
  k := 6
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 22, 22, 26, 30, 30, 30, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry015` is correct. -/
theorem capEntry015_ok : entryOK capEntry015 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6`, inclusion count `6` and floor `8`. -/
def capEntry016 : CapEntry where
  h := 4
  k := 6
  inclusion := 6
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 22, 22, 26, 30, 30, 30, 34, 34, 38, 44, 48, 50, 54]

/-- `capEntry016` is correct. -/
theorem capEntry016_ok : entryOK capEntry016 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6`, inclusion count `6` and floor `64`. -/
def capEntry017 : CapEntry where
  h := 4
  k := 6
  inclusion := 6
  lower := 64
  skip := false
  best := NQ.ofFrac 74 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry017` is correct. -/
theorem capEntry017_ok : entryOK capEntry017 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 7`, inclusion count `7` and floor `64`. -/
def capEntry018 : CapEntry where
  h := 4
  k := 7
  inclusion := 7
  lower := 64
  skip := false
  best := NQ.ofFrac 26 23
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry018` is correct. -/
theorem capEntry018_ok : entryOK capEntry018 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 8`, inclusion count `8` and floor `64`. -/
def capEntry019 : CapEntry where
  h := 4
  k := 8
  inclusion := 8
  lower := 64
  skip := false
  best := NQ.ofFrac 76 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry019` is correct. -/
theorem capEntry019_ok : entryOK capEntry019 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 10`, inclusion count `10` and floor `64`. -/
def capEntry020 : CapEntry where
  h := 4
  k := 10
  inclusion := 10
  lower := 64
  skip := false
  best := NQ.ofFrac 78 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry020` is correct. -/
theorem capEntry020_ok : entryOK capEntry020 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 12`, inclusion count `12` and floor `64`. -/
def capEntry021 : CapEntry where
  h := 4
  k := 12
  inclusion := 12
  lower := 64
  skip := false
  best := NQ.ofFrac 80 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry021` is correct. -/
theorem capEntry021_ok : entryOK capEntry021 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 14`, inclusion count `14` and floor `64`. -/
def capEntry022 : CapEntry where
  h := 4
  k := 14
  inclusion := 14
  lower := 64
  skip := false
  best := NQ.ofFrac 82 67
  ranks := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `capEntry022` is correct. -/
theorem capEntry022_ok : entryOK capEntry022 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 4`, inclusion count `4` and floor `8`. -/
def capEntry023 : CapEntry where
  h := 5
  k := 4
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 39 32
  ranks := [14, 14, 19, 24, 24, 24, 29, 29, 29, 34, 34, 38, 44, 48, 49, 54]

/-- `capEntry023` is correct. -/
theorem capEntry023_ok : entryOK capEntry023 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5`, inclusion count `1` and floor `8`. -/
def capEntry024 : CapEntry where
  h := 5
  k := 5
  inclusion := 1
  lower := 8
  skip := false
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry024` is correct. -/
theorem capEntry024_ok : entryOK capEntry024 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5`, inclusion count `2` and floor `8`. -/
def capEntry025 : CapEntry where
  h := 5
  k := 5
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry025` is correct. -/
theorem capEntry025_ok : entryOK capEntry025 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5`, inclusion count `3` and floor `8`. -/
def capEntry026 : CapEntry where
  h := 5
  k := 5
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry026` is correct. -/
theorem capEntry026_ok : entryOK capEntry026 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5`, inclusion count `5` and floor `8`. -/
def capEntry027 : CapEntry where
  h := 5
  k := 5
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry027` is correct. -/
theorem capEntry027_ok : entryOK capEntry027 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 0`, inclusion count `0` and floor `8`. -/
def capEntry028 : CapEntry where
  h := 6
  k := 0
  inclusion := 0
  lower := 8
  skip := false
  best := NQ.ofFrac 16 15
  ranks := [6, 6, 18, 18, 18, 18, 24, 24, 24, 30, 30, 30, 36, 42, 42, 48]

/-- `capEntry028` is correct. -/
theorem capEntry028_ok : entryOK capEntry028 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 2`, inclusion count `2` and floor `8`. -/
def capEntry029 : CapEntry where
  h := 6
  k := 2
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 9 8
  ranks := [8, 14, 20, 22, 22, 22, 28, 28, 28, 32, 34, 36, 42, 46, 48, 52]

/-- `capEntry029` is correct. -/
theorem capEntry029_ok : entryOK capEntry029 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4`, inclusion count `1` and floor `8`. -/
def capEntry030 : CapEntry where
  h := 6
  k := 4
  inclusion := 1
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry030` is correct. -/
theorem capEntry030_ok : entryOK capEntry030 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4`, inclusion count `2` and floor `8`. -/
def capEntry031 : CapEntry where
  h := 6
  k := 4
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 26, 28, 28, 32, 34, 34, 38, 44, 48, 50, 54]

/-- `capEntry031` is correct. -/
theorem capEntry031_ok : entryOK capEntry031 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4`, inclusion count `3` and floor `8`. -/
def capEntry032 : CapEntry where
  h := 6
  k := 4
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 22, 28, 28, 32, 34, 34, 38, 44, 46, 50, 54]

/-- `capEntry032` is correct. -/
theorem capEntry032_ok : entryOK capEntry032 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4`, inclusion count `4` and floor `8`. -/
def capEntry033 : CapEntry where
  h := 6
  k := 4
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 22, 28, 28, 28, 34, 34, 38, 44, 46, 50, 52]

/-- `capEntry033` is correct. -/
theorem capEntry033_ok : entryOK capEntry033 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 6`, inclusion count `5` and floor `8`. -/
def capEntry034 : CapEntry where
  h := 6
  k := 6
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 21 17
  ranks := [12, 18, 24, 24, 24, 24, 30, 30, 30, 36, 36, 36, 42, 48, 48, 54]

/-- `capEntry034` is correct. -/
theorem capEntry034_ok : entryOK capEntry034 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 6`, inclusion count `6` and floor `8`. -/
def capEntry035 : CapEntry where
  h := 6
  k := 6
  inclusion := 6
  lower := 8
  skip := false
  best := NQ.ofFrac 21 17
  ranks := [12, 18, 24, 24, 24, 24, 30, 30, 30, 36, 36, 36, 42, 48, 48, 54]

/-- `capEntry035` is correct. -/
theorem capEntry035_ok : entryOK capEntry035 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 0`, inclusion count `0` and floor `8`. -/
def capEntry036 : CapEntry where
  h := 8
  k := 0
  inclusion := 0
  lower := 8
  skip := false
  best := NQ.ofFrac 10 9
  ranks := [8, 8, 16, 16, 16, 24, 24, 24, 24, 32, 32, 32, 40, 40, 48, 48]

/-- `capEntry036` is correct. -/
theorem capEntry036_ok : entryOK capEntry036 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 0`, inclusion count `0` and floor `8`, without the physical orders. -/
def capEntry037 : CapEntry where
  h := 8
  k := 0
  inclusion := 0
  lower := 8
  skip := true
  best := NQ.ofFrac 56 51
  ranks := [8, 8, 16, 16, 16, 0, 24, 24, 24, 32, 32, 32, 40, 40, 0, 48]

/-- `capEntry037` is correct. -/
theorem capEntry037_ok : entryOK capEntry037 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 2`, inclusion count `2` and floor `8`. -/
def capEntry038 : CapEntry where
  h := 8
  k := 2
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 7 6
  ranks := [10, 10, 18, 18, 18, 26, 28, 28, 28, 34, 36, 36, 44, 46, 50, 54]

/-- `capEntry038` is correct. -/
theorem capEntry038_ok : entryOK capEntry038 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 4`, inclusion count `2` and floor `8`. -/
def capEntry039 : CapEntry where
  h := 8
  k := 4
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 5 4
  ranks := [12, 12, 20, 20, 20, 28, 32, 32, 32, 36, 36, 40, 44, 48, 52, 56]

/-- `capEntry039` is correct. -/
theorem capEntry039_ok : entryOK capEntry039 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 4`, inclusion count `3` and floor `8`. -/
def capEntry040 : CapEntry where
  h := 8
  k := 4
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 5 4
  ranks := [12, 12, 20, 20, 20, 28, 28, 28, 28, 36, 36, 40, 44, 48, 52, 56]

/-- `capEntry040` is correct. -/
theorem capEntry040_ok : entryOK capEntry040 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 4`, inclusion count `4` and floor `8`. -/
def capEntry041 : CapEntry where
  h := 8
  k := 4
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 11 9
  ranks := [12, 12, 20, 20, 20, 28, 28, 28, 28, 36, 36, 36, 44, 48, 52, 56]

/-- `capEntry041` is correct. -/
theorem capEntry041_ok : entryOK capEntry041 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 6`, inclusion count `3` and floor `8`. -/
def capEntry042 : CapEntry where
  h := 8
  k := 6
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 22 17
  ranks := [14, 14, 22, 22, 22, 30, 30, 30, 30, 38, 38, 38, 46, 52, 54, 54]

/-- `capEntry042` is correct. -/
theorem capEntry042_ok : entryOK capEntry042 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 6`, inclusion count `4` and floor `8`. -/
def capEntry043 : CapEntry where
  h := 8
  k := 6
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 23 18
  ranks := [14, 14, 22, 22, 22, 30, 30, 30, 30, 38, 38, 38, 46, 52, 54, 54]

/-- `capEntry043` is correct. -/
theorem capEntry043_ok : entryOK capEntry043 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 6`, inclusion count `5` and floor `8`. -/
def capEntry044 : CapEntry where
  h := 8
  k := 6
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 23 18
  ranks := [14, 14, 22, 22, 22, 30, 30, 30, 30, 38, 38, 38, 46, 46, 54, 54]

/-- `capEntry044` is correct. -/
theorem capEntry044_ok : entryOK capEntry044 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 6`, inclusion count `6` and floor `8`. -/
def capEntry045 : CapEntry where
  h := 8
  k := 6
  inclusion := 6
  lower := 8
  skip := false
  best := NQ.ofFrac 23 18
  ranks := [14, 14, 22, 22, 22, 30, 30, 30, 30, 38, 38, 38, 46, 46, 54, 54]

/-- `capEntry045` is correct. -/
theorem capEntry045_ok : entryOK capEntry045 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 8`, inclusion count `2` and floor `8`. -/
def capEntry046 : CapEntry where
  h := 8
  k := 8
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 4 3
  ranks := [16, 16, 24, 24, 24, 32, 32, 32, 32, 40, 40, 40, 48, 48, 56, 56]

/-- `capEntry046` is correct. -/
theorem capEntry046_ok : entryOK capEntry046 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 8`, inclusion count `3` and floor `8`. -/
def capEntry047 : CapEntry where
  h := 8
  k := 8
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 4 3
  ranks := [16, 16, 24, 24, 24, 32, 32, 32, 32, 40, 40, 40, 48, 48, 56, 56]

/-- `capEntry047` is correct. -/
theorem capEntry047_ok : entryOK capEntry047 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 8`, inclusion count `4` and floor `8`. -/
def capEntry048 : CapEntry where
  h := 8
  k := 8
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 4 3
  ranks := [16, 16, 24, 24, 24, 32, 32, 32, 32, 40, 40, 40, 48, 48, 56, 56]

/-- `capEntry048` is correct. -/
theorem capEntry048_ok : entryOK capEntry048 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 8`, inclusion count `5` and floor `8`. -/
def capEntry049 : CapEntry where
  h := 8
  k := 8
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 4 3
  ranks := [16, 16, 24, 24, 24, 32, 32, 32, 32, 40, 40, 40, 48, 48, 56, 56]

/-- `capEntry049` is correct. -/
theorem capEntry049_ok : entryOK capEntry049 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 8`, inclusion count `8` and floor `8`. -/
def capEntry050 : CapEntry where
  h := 8
  k := 8
  inclusion := 8
  lower := 8
  skip := false
  best := NQ.ofFrac 4 3
  ranks := [16, 16, 24, 24, 24, 32, 32, 32, 32, 40, 40, 40, 48, 48, 56, 56]

/-- `capEntry050` is correct. -/
theorem capEntry050_ok : entryOK capEntry050 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 10`, inclusion count `2` and floor `8`. -/
def capEntry051 : CapEntry where
  h := 8
  k := 10
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 25 18
  ranks := [18, 18, 26, 26, 26, 34, 34, 34, 34, 42, 44, 44, 52, 52, 58, 60]

/-- `capEntry051` is correct. -/
theorem capEntry051_ok : entryOK capEntry051 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 10`, inclusion count `3` and floor `8`. -/
def capEntry052 : CapEntry where
  h := 8
  k := 10
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 25 18
  ranks := [18, 18, 26, 26, 26, 34, 34, 34, 34, 42, 42, 42, 52, 52, 58, 60]

/-- `capEntry052` is correct. -/
theorem capEntry052_ok : entryOK capEntry052 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 10`, inclusion count `4` and floor `8`. -/
def capEntry053 : CapEntry where
  h := 8
  k := 10
  inclusion := 4
  lower := 8
  skip := false
  best := NQ.ofFrac 25 18
  ranks := [18, 18, 26, 26, 26, 34, 34, 34, 34, 42, 42, 42, 50, 50, 58, 60]

/-- `capEntry053` is correct. -/
theorem capEntry053_ok : entryOK capEntry053 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 10`, inclusion count `5` and floor `8`. -/
def capEntry054 : CapEntry where
  h := 8
  k := 10
  inclusion := 5
  lower := 8
  skip := false
  best := NQ.ofFrac 25 18
  ranks := [18, 18, 26, 26, 26, 34, 34, 34, 34, 42, 42, 42, 50, 50, 58, 58]

/-- `capEntry054` is correct. -/
theorem capEntry054_ok : entryOK capEntry054 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 10`, inclusion count `7` and floor `8`. -/
def capEntry055 : CapEntry where
  h := 8
  k := 10
  inclusion := 7
  lower := 8
  skip := false
  best := NQ.ofFrac 25 18
  ranks := [18, 18, 26, 26, 26, 34, 34, 34, 34, 42, 42, 42, 50, 50, 58, 58]

/-- `capEntry055` is correct. -/
theorem capEntry055_ok : entryOK capEntry055 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 12`, inclusion count `3` and floor `8`. -/
def capEntry056 : CapEntry where
  h := 8
  k := 12
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 13 9
  ranks := [20, 20, 28, 28, 28, 36, 36, 36, 36, 44, 44, 44, 52, 56, 60, 64]

/-- `capEntry056` is correct. -/
theorem capEntry056_ok : entryOK capEntry056 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 14`, inclusion count `2` and floor `8`. -/
def capEntry057 : CapEntry where
  h := 8
  k := 14
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 26 17
  ranks := [22, 22, 30, 30, 30, 38, 38, 38, 38, 46, 46, 46, 54, 60, 62, 62]

/-- `capEntry057` is correct. -/
theorem capEntry057_ok : entryOK capEntry057 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 14`, inclusion count `3` and floor `8`. -/
def capEntry058 : CapEntry where
  h := 8
  k := 14
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 3 2
  ranks := [22, 22, 30, 30, 30, 38, 38, 38, 38, 46, 46, 46, 54, 60, 62, 62]

/-- `capEntry058` is correct. -/
theorem capEntry058_ok : entryOK capEntry058 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 16`, inclusion count `2` and floor `8`. -/
def capEntry059 : CapEntry where
  h := 8
  k := 16
  inclusion := 2
  lower := 8
  skip := false
  best := NQ.ofFrac 14 9
  ranks := [24, 24, 32, 32, 32, 40, 40, 40, 40, 48, 48, 48, 56, 56, 64, 64]

/-- `capEntry059` is correct. -/
theorem capEntry059_ok : entryOK capEntry059 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 16`, inclusion count `3` and floor `8`. -/
def capEntry060 : CapEntry where
  h := 8
  k := 16
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 14 9
  ranks := [24, 24, 32, 32, 32, 40, 40, 40, 40, 48, 48, 48, 56, 56, 64, 64]

/-- `capEntry060` is correct. -/
theorem capEntry060_ok : entryOK capEntry060 = true := by decide +kernel

/-- The ranks at `h = 8`, `k = 18`, inclusion count `3` and floor `8`. -/
def capEntry061 : CapEntry where
  h := 8
  k := 18
  inclusion := 3
  lower := 8
  skip := false
  best := NQ.ofFrac 29 18
  ranks := [26, 26, 34, 34, 34, 42, 42, 42, 42, 50, 50, 50, 58, 58, 66, 68]

/-- `capEntry061` is correct. -/
theorem capEntry061_ok : entryOK capEntry061 = true := by decide +kernel

/-- The ranks at `h = 12`, `k = 0`, inclusion count `0` and floor `8`. -/
def capEntry062 : CapEntry where
  h := 12
  k := 0
  inclusion := 0
  lower := 8
  skip := false
  best := NQ.ofFrac 6 5
  ranks := [12, 12, 24, 24, 24, 24, 24, 24, 24, 36, 36, 36, 36, 48, 48, 48]

/-- `capEntry062` is correct. -/
theorem capEntry062_ok : entryOK capEntry062 = true := by decide +kernel

/-- The ranks at `h = 13`, `k = 0`, inclusion count `0` and floor `8`. -/
def capEntry063 : CapEntry where
  h := 13
  k := 0
  inclusion := 0
  lower := 8
  skip := false
  best := NQ.ofFrac 39 32
  ranks := [13, 13, 26, 26, 26, 26, 26, 26, 26, 26, 39, 39, 39, 52, 52, 52]

/-- `capEntry063` is correct. -/
theorem capEntry063_ok : entryOK capEntry063 = true := by decide +kernel

/-- The ranks at `h = 20`, `k = 0`, inclusion count `0` and floor `8`. -/
def capEntry064 : CapEntry where
  h := 20
  k := 0
  inclusion := 0
  lower := 8
  skip := false
  best := NQ.ofFrac 4 3
  ranks := [20, 20, 20, 20, 20, 20, 40, 40, 40, 40, 40, 40, 40, 40, 60, 60]

/-- `capEntry064` is correct. -/
theorem capEntry064_ok : entryOK capEntry064 = true := by decide +kernel

/-- The ranks at `h = 22`, `k = 0`, inclusion count `0` and floor `8`. -/
def capEntry065 : CapEntry where
  h := 22
  k := 0
  inclusion := 0
  lower := 8
  skip := false
  best := NQ.ofFrac 11 8
  ranks := [22, 22, 22, 22, 22, 22, 22, 22, 44, 44, 44, 44, 44, 44, 44, 66]

/-- `capEntry065` is correct. -/
theorem capEntry065_ok : entryOK capEntry065 = true := by decide +kernel

/-- The rank table. -/
def capTable : List CapEntry := [capEntry000, capEntry001, capEntry002, capEntry003, capEntry004,
    capEntry005, capEntry006, capEntry007, capEntry008, capEntry009, capEntry010, capEntry011,
    capEntry012, capEntry013, capEntry014, capEntry015, capEntry016, capEntry017, capEntry018,
    capEntry019, capEntry020, capEntry021, capEntry022, capEntry023, capEntry024, capEntry025,
    capEntry026, capEntry027, capEntry028, capEntry029, capEntry030, capEntry031, capEntry032,
    capEntry033, capEntry034, capEntry035, capEntry036, capEntry037, capEntry038, capEntry039,
    capEntry040, capEntry041, capEntry042, capEntry043, capEntry044, capEntry045, capEntry046,
    capEntry047, capEntry048, capEntry049, capEntry050, capEntry051, capEntry052, capEntry053,
    capEntry054, capEntry055, capEntry056, capEntry057, capEntry058, capEntry059, capEntry060,
    capEntry061, capEntry062, capEntry063, capEntry064, capEntry065]

/-- Every entry of the rank table is correct. -/
theorem capTable_ok : capTable.all entryOK = true := by
  simp only [capTable, List.all_cons, List.all_nil, capEntry000_ok, capEntry001_ok, capEntry002_ok,
    capEntry003_ok, capEntry004_ok, capEntry005_ok, capEntry006_ok, capEntry007_ok, capEntry008_ok,
    capEntry009_ok, capEntry010_ok, capEntry011_ok, capEntry012_ok, capEntry013_ok, capEntry014_ok,
    capEntry015_ok, capEntry016_ok, capEntry017_ok, capEntry018_ok, capEntry019_ok, capEntry020_ok,
    capEntry021_ok, capEntry022_ok, capEntry023_ok, capEntry024_ok, capEntry025_ok, capEntry026_ok,
    capEntry027_ok, capEntry028_ok, capEntry029_ok, capEntry030_ok, capEntry031_ok, capEntry032_ok,
    capEntry033_ok, capEntry034_ok, capEntry035_ok, capEntry036_ok, capEntry037_ok, capEntry038_ok,
    capEntry039_ok, capEntry040_ok, capEntry041_ok, capEntry042_ok, capEntry043_ok, capEntry044_ok,
    capEntry045_ok, capEntry046_ok, capEntry047_ok, capEntry048_ok, capEntry049_ok, capEntry050_ok,
    capEntry051_ok, capEntry052_ok, capEntry053_ok, capEntry054_ok, capEntry055_ok, capEntry056_ok,
    capEntry057_ok, capEntry058_ok, capEntry059_ok, capEntry060_ok, capEntry061_ok, capEntry062_ok,
    capEntry063_ok, capEntry064_ok, capEntry065_ok, Bool.and_true]
end Erdos361.Certificates.Row0SmallCells
