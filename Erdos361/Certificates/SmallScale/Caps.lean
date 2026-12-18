module

public import Erdos361.Certificates.SmallScale.Checker

/-!
# Small-scale rank table

The rank table of the certificate at `S = 7/30`. Each entry
is checked by `decide +kernel` on `entryOK`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.SmallScale

/-- The ranks at `h = 2`, `k = 6` and inclusion count `1`. -/
def capEntry00 : CapEntry where
  h := 2
  k := 6
  inclusion := 1
  best := NQ.ofFrac 9 8
  ranks := [12, 14, 20, 22, 22, 24, 28, 28, 30, 32, 34, 36, 42, 46, 48, 52]

/-- `capEntry00` is correct. -/
theorem capEntry00_ok : entryOK capEntry00 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 2` and inclusion count `2`. -/
def capEntry01 : CapEntry where
  h := 4
  k := 2
  inclusion := 2
  best := NQ.ofFrac 16 15
  ranks := [10, 10, 18, 20, 20, 22, 26, 26, 28, 30, 32, 34, 40, 44, 46, 50]

/-- `capEntry01` is correct. -/
theorem capEntry01_ok : entryOK capEntry01 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4` and inclusion count `1`. -/
def capEntry02 : CapEntry where
  h := 4
  k := 4
  inclusion := 1
  best := NQ.ofFrac 56 51
  ranks := [8, 12, 16, 20, 20, 24, 28, 24, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry02` is correct. -/
theorem capEntry02_ok : entryOK capEntry02 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4` and inclusion count `2`. -/
def capEntry03 : CapEntry where
  h := 4
  k := 4
  inclusion := 2
  best := NQ.ofFrac 56 51
  ranks := [8, 12, 16, 20, 20, 24, 28, 24, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry03` is correct. -/
theorem capEntry03_ok : entryOK capEntry03 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4` and inclusion count `3`. -/
def capEntry04 : CapEntry where
  h := 4
  k := 4
  inclusion := 3
  best := NQ.ofFrac 56 51
  ranks := [8, 12, 16, 20, 20, 24, 28, 24, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry04` is correct. -/
theorem capEntry04_ok : entryOK capEntry04 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 4` and inclusion count `4`. -/
def capEntry05 : CapEntry where
  h := 4
  k := 4
  inclusion := 4
  best := NQ.ofFrac 56 51
  ranks := [8, 12, 16, 20, 20, 24, 28, 24, 28, 32, 32, 36, 40, 44, 48, 52]

/-- `capEntry05` is correct. -/
theorem capEntry05_ok : entryOK capEntry05 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6` and inclusion count `2`. -/
def capEntry06 : CapEntry where
  h := 4
  k := 6
  inclusion := 2
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 24, 24, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry06` is correct. -/
theorem capEntry06_ok : entryOK capEntry06 = true := by decide +kernel

/-- The ranks at `h = 4`, `k = 6` and inclusion count `3`. -/
def capEntry07 : CapEntry where
  h := 4
  k := 6
  inclusion := 3
  best := NQ.ofFrac 19 16
  ranks := [14, 14, 22, 22, 22, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry07` is correct. -/
theorem capEntry07_ok : entryOK capEntry07 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 4` and inclusion count `4`. -/
def capEntry08 : CapEntry where
  h := 5
  k := 4
  inclusion := 4
  best := NQ.ofFrac 39 32
  ranks := [14, 14, 19, 24, 24, 24, 29, 29, 29, 34, 34, 38, 44, 48, 49, 54]

/-- `capEntry08` is correct. -/
theorem capEntry08_ok : entryOK capEntry08 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5` and inclusion count `1`. -/
def capEntry09 : CapEntry where
  h := 5
  k := 5
  inclusion := 1
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry09` is correct. -/
theorem capEntry09_ok : entryOK capEntry09 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5` and inclusion count `2`. -/
def capEntry10 : CapEntry where
  h := 5
  k := 5
  inclusion := 2
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry10` is correct. -/
theorem capEntry10_ok : entryOK capEntry10 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5` and inclusion count `3`. -/
def capEntry11 : CapEntry where
  h := 5
  k := 5
  inclusion := 3
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry11` is correct. -/
theorem capEntry11_ok : entryOK capEntry11 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5` and inclusion count `4`. -/
def capEntry12 : CapEntry where
  h := 5
  k := 5
  inclusion := 4
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry12` is correct. -/
theorem capEntry12_ok : entryOK capEntry12 = true := by decide +kernel

/-- The ranks at `h = 5`, `k = 5` and inclusion count `5`. -/
def capEntry13 : CapEntry where
  h := 5
  k := 5
  inclusion := 5
  best := NQ.ofFrac 5 4
  ranks := [15, 15, 20, 25, 25, 25, 30, 30, 30, 35, 35, 35, 45, 45, 50, 55]

/-- `capEntry13` is correct. -/
theorem capEntry13_ok : entryOK capEntry13 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 2` and inclusion count `1`. -/
def capEntry14 : CapEntry where
  h := 6
  k := 2
  inclusion := 1
  best := NQ.ofFrac 9 8
  ranks := [8, 14, 20, 22, 22, 24, 28, 28, 30, 32, 34, 36, 42, 46, 48, 52]

/-- `capEntry14` is correct. -/
theorem capEntry14_ok : entryOK capEntry14 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 2` and inclusion count `2`. -/
def capEntry15 : CapEntry where
  h := 6
  k := 2
  inclusion := 2
  best := NQ.ofFrac 9 8
  ranks := [8, 14, 20, 22, 22, 22, 28, 28, 28, 32, 34, 36, 42, 46, 48, 52]

/-- `capEntry15` is correct. -/
theorem capEntry15_ok : entryOK capEntry15 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4` and inclusion count `1`. -/
def capEntry16 : CapEntry where
  h := 6
  k := 4
  inclusion := 1
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 26, 30, 30, 32, 34, 36, 38, 44, 48, 50, 54]

/-- `capEntry16` is correct. -/
theorem capEntry16_ok : entryOK capEntry16 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4` and inclusion count `2`. -/
def capEntry17 : CapEntry where
  h := 6
  k := 4
  inclusion := 2
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 26, 28, 28, 32, 34, 34, 38, 44, 48, 50, 54]

/-- `capEntry17` is correct. -/
theorem capEntry17_ok : entryOK capEntry17 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4` and inclusion count `3`. -/
def capEntry18 : CapEntry where
  h := 6
  k := 4
  inclusion := 3
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 22, 28, 28, 32, 34, 34, 38, 44, 46, 50, 54]

/-- `capEntry18` is correct. -/
theorem capEntry18_ok : entryOK capEntry18 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 4` and inclusion count `4`. -/
def capEntry19 : CapEntry where
  h := 6
  k := 4
  inclusion := 4
  best := NQ.ofFrac 19 16
  ranks := [10, 16, 22, 22, 22, 22, 28, 28, 28, 34, 34, 38, 44, 46, 50, 52]

/-- `capEntry19` is correct. -/
theorem capEntry19_ok : entryOK capEntry19 = true := by decide +kernel

/-- The ranks at `h = 6`, `k = 6` and inclusion count `6`. -/
def capEntry20 : CapEntry where
  h := 6
  k := 6
  inclusion := 6
  best := NQ.ofFrac 21 17
  ranks := [12, 18, 24, 24, 24, 24, 30, 30, 30, 36, 36, 36, 42, 48, 48, 54]

/-- `capEntry20` is correct. -/
theorem capEntry20_ok : entryOK capEntry20 = true := by decide +kernel

/-- The ranks at `h = 9`, `k = 0` and inclusion count `0`. -/
def capEntry21 : CapEntry where
  h := 9
  k := 0
  inclusion := 0
  best := NQ.ofFrac 45 38
  ranks := [9, 9, 18, 18, 18, 18, 27, 27, 27, 27, 36, 36, 36, 45, 45, 54]

/-- `capEntry21` is correct. -/
theorem capEntry21_ok : entryOK capEntry21 = true := by decide +kernel

/-- The ranks at `h = 20`, `k = 0` and inclusion count `0`. -/
def capEntry22 : CapEntry where
  h := 20
  k := 0
  inclusion := 0
  best := NQ.ofFrac 4 3
  ranks := [20, 20, 20, 20, 20, 20, 40, 40, 40, 40, 40, 40, 40, 40, 60, 60]

/-- `capEntry22` is correct. -/
theorem capEntry22_ok : entryOK capEntry22 = true := by decide +kernel

/-- The rank table. -/
def capTable : List CapEntry := [capEntry00, capEntry01, capEntry02, capEntry03, capEntry04,
    capEntry05, capEntry06, capEntry07, capEntry08, capEntry09, capEntry10, capEntry11, capEntry12,
    capEntry13, capEntry14, capEntry15, capEntry16, capEntry17, capEntry18, capEntry19, capEntry20,
    capEntry21, capEntry22]

/-- Every entry of the rank table is correct. -/
theorem capTable_ok : capTable.all entryOK = true := by
  simp only [capTable, List.all_cons, List.all_nil, capEntry00_ok, capEntry01_ok, capEntry02_ok,
    capEntry03_ok, capEntry04_ok, capEntry05_ok, capEntry06_ok, capEntry07_ok, capEntry08_ok,
    capEntry09_ok, capEntry10_ok, capEntry11_ok, capEntry12_ok, capEntry13_ok, capEntry14_ok,
    capEntry15_ok, capEntry16_ok, capEntry17_ok, capEntry18_ok, capEntry19_ok, capEntry20_ok,
    capEntry21_ok, capEntry22_ok, Bool.and_true]
end Erdos361.Certificates.SmallScale
