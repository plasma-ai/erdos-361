module

public import Erdos361.UpperBound.Rows.Row0Ranges.G38CellSound

/-! # Closed G38 cells at the fixed cutoff -/

@[expose] public section

namespace Erdos361.Row0Ranges

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def cell000 : G38Cell := ⟨2 / 45, 161 / 3600, 69879 / 10000000, 4707 / 625000, 8 / 3645, 75623 / 10000000, 7⟩
private theorem bound000 : Range (2 / 45) (161 / 3600) := by
  simpa [cell000] using (cell000.scaled (by decide +kernel))

private def cell001 : G38Cell := ⟨161 / 3600, 323 / 7200, 4381 / 625000, 74511 / 10000000, 7 / 2430, 36107 / 5000000, 7⟩
private theorem bound001 : Range (161 / 3600) (323 / 7200) := by
  simpa [cell001] using (cell001.scaled (by decide +kernel))

private def cell002 : G38Cell := ⟨323 / 7200, 647 / 14400, 17551 / 2500000, 74111 / 10000000, 13 / 4860, 72339 / 10000000, 7⟩
private theorem bound002 : Range (323 / 7200) (647 / 14400) := by
  simpa [cell002] using (cell002.scaled (by decide +kernel))

private def cell003 : G38Cell := ⟨647 / 14400, 259 / 5760, 70259 / 10000000, 7391 / 1000000, 5 / 1296, 34057 / 5000000, 7⟩
private theorem bound003 : Range (647 / 14400) (259 / 5760) := by
  simpa [cell003] using (cell003.scaled (by decide +kernel))

private def cell004 : G38Cell := ⟨259 / 5760, 9 / 200, 70313 / 10000000, 73709 / 10000000, 49 / 12960, 6809 / 1000000, 7⟩
private theorem bound004 : Range (259 / 5760) (9 / 200) := by
  simpa [cell004] using (cell004.scaled (by decide +kernel))

private def cell005 : G38Cell := ⟨9 / 200, 649 / 14400, 35211 / 5000000, 18327 / 2500000, 1 / 270, 33893 / 5000000, 7⟩
private theorem bound005 : Range (9 / 200) (649 / 14400) := by
  simpa [cell005] using (cell005.scaled (by decide +kernel))

private def cell006 : G38Cell := ⟨649 / 14400, 13 / 288, 7053 / 1000000, 18227 / 2500000, 23 / 6480, 67739 / 10000000, 7⟩
private theorem bound006 : Range (649 / 14400) (13 / 288) := by
  simpa [cell006] using (cell006.scaled (by decide +kernel))

private def cell007 : G38Cell := ⟨13 / 288, 163 / 3600, 70747 / 10000000, 72107 / 10000000, 11 / 3240, 67131 / 10000000, 7⟩
private theorem bound007 : Range (13 / 288) (163 / 3600) := by
  simpa [cell007] using (cell007.scaled (by decide +kernel))

private def cell008 : G38Cell := ⟨163 / 3600, 41 / 900, 71181 / 10000000, 8813 / 1250000, 1 / 324, 13183 / 2000000, 7⟩
private theorem bound008 : Range (163 / 3600) (41 / 900) := by
  simpa [cell008] using (cell008.scaled (by decide +kernel))

private def cell009 : G38Cell := ⟨41 / 900, 11 / 240, 14323 / 2000000, 34451 / 5000000, 1 / 405, 65727 / 10000000, 7⟩
private theorem bound009 : Range (41 / 900) (11 / 240) := by
  simpa [cell009] using (cell009.scaled (by decide +kernel))

private def cell010 : G38Cell := ⟨11 / 240, 661 / 14400, 17931 / 2500000, 68501 / 10000000, 1 / 360, 8017 / 1250000, 7⟩
private theorem bound010 : Range (11 / 240) (661 / 14400) := by
  simpa [cell010] using (cell010.scaled (by decide +kernel))

private def cell011 : G38Cell := ⟨661 / 14400, 331 / 7200, 8979 / 1250000, 681 / 100000, 11 / 4320, 64347 / 10000000, 7⟩
private theorem bound011 : Range (661 / 14400) (331 / 7200) := by
  simpa [cell011] using (cell011.scaled (by decide +kernel))

private def cell012 : G38Cell := ⟨331 / 7200, 83 / 1800, 72049 / 10000000, 67299 / 10000000, 1 / 432, 15999 / 2500000, 7⟩
private theorem bound012 : Range (331 / 7200) (83 / 1800) := by
  simpa [cell012] using (cell012.scaled (by decide +kernel))

private def cell013 : G38Cell := ⟨83 / 1800, 167 / 3600, 72483 / 10000000, 64307 / 10000000, 1 / 540, 31647 / 5000000, 7⟩
private theorem bound013 : Range (83 / 1800) (167 / 3600) := by
  simpa [cell013] using (cell013.scaled (by decide +kernel))

private def cell014 : G38Cell := ⟨167 / 3600, 67 / 1440, 727 / 100000, 12979 / 2000000, 1 / 720, 31857 / 5000000, 7⟩
private theorem bound014 : Range (167 / 3600) (67 / 1440) := by
  simpa [cell014] using (cell014.scaled (by decide +kernel))

private def cell015 : G38Cell := ⟨67 / 1440, 7 / 150, 72917 / 10000000, 32047 / 5000000, 1 / 1440, 32453 / 5000000, 7⟩
private theorem bound015 : Range (67 / 1440) (7 / 150) := by
  simpa [cell015] using (cell015.scaled (by decide +kernel))

private def cell016 : G38Cell := ⟨7 / 150, 3 / 64, 73243 / 10000000, 15723 / 2500000, 0, 65537 / 10000000, 7⟩
private theorem bound016 : Range (7 / 150) (3 / 64) := by
  simpa [cell016] using (cell016.scaled (by decide +kernel))

private def cell017 : G38Cell := ⟨3 / 64, 451 / 9600, 14681 / 2000000, 62291 / 10000000, 0, 8087 / 1250000, 7⟩
private theorem bound017 : Range (3 / 64) (451 / 9600) := by
  simpa [cell017] using (cell017.scaled (by decide +kernel))

private def cell018 : G38Cell := ⟨451 / 9600, 113 / 2400, 2299 / 312500, 6169 / 1000000, 0, 63853 / 10000000, 7⟩
private theorem bound018 : Range (451 / 9600) (113 / 2400) := by
  simpa [cell018] using (cell018.scaled (by decide +kernel))

private def cell019 : G38Cell := ⟨113 / 2400, 151 / 3200, 73731 / 10000000, 61089 / 10000000, 0, 63011 / 10000000, 7⟩
private theorem bound019 : Range (113 / 2400) (151 / 3200) := by
  simpa [cell019] using (cell019.scaled (by decide +kernel))

private def cell020 : G38Cell := ⟨151 / 3200, 227 / 4800, 36947 / 5000000, 7561 / 1250000, 0, 62169 / 10000000, 7⟩
private theorem bound020 : Range (151 / 3200) (227 / 4800) := by
  simpa [cell020] using (cell020.scaled (by decide +kernel))

private def cell021 : G38Cell := ⟨227 / 4800, 91 / 1920, 9257 / 1250000, 59887 / 10000000, 0, 3833 / 625000, 7⟩
private theorem bound021 : Range (227 / 4800) (91 / 1920) := by
  simpa [cell021] using (cell021.scaled (by decide +kernel))

private def cell022 : G38Cell := ⟨91 / 1920, 19 / 400, 74219 / 10000000, 29643 / 5000000, 0, 12097 / 2000000, 7⟩
private theorem bound022 : Range (91 / 1920) (19 / 400) := by
  simpa [cell022] using (cell022.scaled (by decide +kernel))

private def cell023 : G38Cell := ⟨19 / 400, 457 / 9600, 37191 / 5000000, 11737 / 2000000, 0, 59643 / 10000000, 7⟩
private theorem bound023 : Range (19 / 400) (457 / 9600) := by
  simpa [cell023] using (cell023.scaled (by decide +kernel))

private def cell024 : G38Cell := ⟨457 / 9600, 229 / 4800, 14909 / 2000000, 14521 / 2500000, 0, 58801 / 10000000, 7⟩
private theorem bound024 : Range (457 / 9600) (229 / 4800) := by
  simpa [cell024] using (cell024.scaled (by decide +kernel))

private def cell025 : G38Cell := ⟨229 / 4800, 153 / 3200, 18677 / 2500000, 57483 / 10000000, 0, 28979 / 5000000, 7⟩
private theorem bound025 : Range (229 / 4800) (153 / 3200) := by
  simpa [cell025] using (cell025.scaled (by decide +kernel))

private def cell026 : G38Cell := ⟨153 / 3200, 23 / 480, 7487 / 1000000, 28441 / 5000000, 0, 57117 / 10000000, 7⟩
private theorem bound026 : Range (153 / 3200) (23 / 480) := by
  simpa [cell026] using (cell026.scaled (by decide +kernel))

private def cell027 : G38Cell := ⟨23 / 480, 461 / 9600, 75033 / 10000000, 56281 / 10000000, 0, 2251 / 400000, 7⟩
private theorem bound027 : Range (23 / 480) (461 / 9600) := by
  simpa [cell027] using (cell027.scaled (by decide +kernel))

private def cell028 : G38Cell := ⟨461 / 9600, 923 / 19200, 37557 / 5000000, 55981 / 10000000, 0, 27927 / 5000000, 7⟩
private theorem bound028 : Range (461 / 9600) (923 / 19200) := by
  simpa [cell028] using (cell028.scaled (by decide +kernel))

private def cell029 : G38Cell := ⟨923 / 19200, 77 / 1600, 18799 / 2500000, 87 / 15625, 0, 55433 / 10000000, 7⟩
private theorem bound029 : Range (923 / 19200) (77 / 1600) := by
  simpa [cell029] using (cell029.scaled (by decide +kernel))

private def cell030 : G38Cell := ⟨77 / 1600, 37 / 768, 75277 / 10000000, 2769 / 500000, 0, 13753 / 2500000, 7⟩
private theorem bound030 : Range (77 / 1600) (37 / 768) := by
  simpa [cell030] using (cell030.scaled (by decide +kernel))

private def cell031 : G38Cell := ⟨37 / 768, 463 / 9600, 75359 / 10000000, 55079 / 10000000, 0, 5459 / 1000000, 7⟩
private theorem bound031 : Range (37 / 768) (463 / 9600) := by
  simpa [cell031] using (cell031.scaled (by decide +kernel))

private def cell032 : G38Cell := ⟨463 / 9600, 29 / 600, 75521 / 10000000, 10401 / 2000000, 0, 53749 / 10000000, 7⟩
private theorem bound032 : Range (463 / 9600) (29 / 600) := by
  simpa [cell032] using (cell032.scaled (by decide +kernel))

private def cell033 : G38Cell := ⟨29 / 600, 31 / 640, 18921 / 2500000, 51399 / 10000000, 0, 52907 / 10000000, 7⟩
private theorem bound033 : Range (29 / 600) (31 / 640) := by
  simpa [cell033] using (cell033.scaled (by decide +kernel))

private def cell034 : G38Cell := ⟨31 / 640, 233 / 4800, 75847 / 10000000, 6349 / 1250000, 0, 10413 / 2000000, 7⟩
private theorem bound034 : Range (31 / 640) (233 / 4800) := by
  simpa [cell034] using (cell034.scaled (by decide +kernel))

private def cell035 : G38Cell := ⟨233 / 4800, 467 / 9600, 7601 / 1000000, 25093 / 5000000, 0, 25611 / 5000000, 7⟩
private theorem bound035 : Range (233 / 4800) (467 / 9600) := by
  simpa [cell035] using (cell035.scaled (by decide +kernel))

private def cell036 : G38Cell := ⟨467 / 9600, 39 / 800, 19043 / 2500000, 2479 / 500000, 0, 50381 / 10000000, 7⟩
private theorem bound036 : Range (467 / 9600) (39 / 800) := by
  simpa [cell036] using (cell036.scaled (by decide +kernel))

private def cell037 : G38Cell := ⟨39 / 800, 469 / 9600, 15267 / 2000000, 24487 / 5000000, 0, 49539 / 10000000, 7⟩
private theorem bound037 : Range (39 / 800) (469 / 9600) := by
  simpa [cell037] using (cell037.scaled (by decide +kernel))

private def cell038 : G38Cell := ⟨469 / 9600, 47 / 960, 38249 / 5000000, 48367 / 10000000, 0, 48697 / 10000000, 7⟩
private theorem bound038 : Range (469 / 9600) (47 / 960) := by
  simpa [cell038] using (cell038.scaled (by decide +kernel))

private def cell039 : G38Cell := ⟨47 / 960, 157 / 3200, 76661 / 10000000, 47761 / 10000000, 0, 23927 / 5000000, 7⟩
private theorem bound039 : Range (47 / 960) (157 / 3200) := by
  simpa [cell039] using (cell039.scaled (by decide +kernel))

private def cell040 : G38Cell := ⟨157 / 3200, 59 / 1200, 76823 / 10000000, 9431 / 2000000, 0, 47013 / 10000000, 7⟩
private theorem bound040 : Range (157 / 3200) (59 / 1200) := by
  simpa [cell040] using (cell040.scaled (by decide +kernel))

private def cell041 : G38Cell := ⟨59 / 1200, 79 / 1600, 77149 / 10000000, 46841 / 10000000, 0, 46527 / 10000000, 7⟩
private theorem bound041 : Range (59 / 1200) (79 / 1600) := by
  simpa [cell041] using (cell041.scaled (by decide +kernel))

private def cell042 : G38Cell := ⟨79 / 1600, 119 / 2400, 38737 / 5000000, 53519 / 10000000, 0, 48611 / 10000000, 7⟩
private theorem bound042 : Range (79 / 1600) (119 / 2400) := by
  simpa [cell042] using (cell042.scaled (by decide +kernel))

private def cell043 : G38Cell := ⟨119 / 2400, 1 / 20, 1 / 128, 28027 / 5000000, 0, 1 / 200, 7⟩
private theorem bound043 : Range (119 / 2400) (1 / 20) := by
  simpa [cell043] using (cell043.scaled (by decide +kernel))

private def cell044 : G38Cell := ⟨1 / 20, 37 / 720, 10037 / 1250000, 5017 / 1000000, 0, 44753 / 10000000, 7⟩
private theorem bound044 : Range (1 / 20) (37 / 720) := by
  simpa [cell044] using (cell044.scaled (by decide +kernel))

private def cell045 : G38Cell := ⟨37 / 720, 5 / 96, 15171 / 2000000, 52683 / 10000000, 0, 39351 / 10000000, 8⟩
private theorem bound045 : Range (37 / 720) (5 / 96) := by
  simpa [cell045] using (cell045.scaled (by decide +kernel))

private def cell046 : G38Cell := ⟨5 / 96, 151 / 2880, 75321 / 10000000, 13639 / 2500000, 0, 36651 / 10000000, 8⟩
private theorem bound046 : Range (5 / 96) (151 / 2880) := by
  simpa [cell046] using (cell046.scaled (by decide +kernel))

private def cell047 : G38Cell := ⟨151 / 2880, 19 / 360, 37527 / 5000000, 53921 / 10000000, 0, 679 / 200000, 8⟩
private theorem bound047 : Range (151 / 2880) (19 / 360) := by
  simpa [cell047] using (cell047.scaled (by decide +kernel))

private def cell048 : G38Cell := ⟨19 / 360, 17 / 320, 74787 / 10000000, 52083 / 10000000, 0, 1 / 320, 8⟩
private theorem bound048 : Range (19 / 360) (17 / 320) := by
  simpa [cell048] using (cell048.scaled (by decide +kernel))

private def cell049 : G38Cell := ⟨17 / 320, 77 / 1440, 1863 / 250000, 10049 / 2000000, 0, 28549 / 10000000, 8⟩
private theorem bound049 : Range (17 / 320) (77 / 1440) := by
  simpa [cell049] using (cell049.scaled (by decide +kernel))

private def cell050 : G38Cell := ⟨77 / 1440, 31 / 576, 74253 / 10000000, 24203 / 5000000, 0, 3231 / 1250000, 8⟩
private theorem bound050 : Range (77 / 1440) (31 / 576) := by
  simpa [cell050] using (cell050.scaled (by decide +kernel))

private def cell051 : G38Cell := ⟨31 / 576, 13 / 240, 36993 / 5000000, 5821 / 1250000, 0, 5787 / 2500000, 8⟩
private theorem bound051 : Range (31 / 576) (13 / 240) := by
  simpa [cell051] using (cell051.scaled (by decide +kernel))

private def cell052 : G38Cell := ⟨13 / 240, 313 / 5760, 36859 / 5000000, 45649 / 10000000, 0, 21797 / 10000000, 8⟩
private theorem bound052 : Range (13 / 240) (313 / 5760) := by
  simpa [cell052] using (cell052.scaled (by decide +kernel))

private def cell053 : G38Cell := ⟨313 / 5760, 157 / 2880, 14717 / 2000000, 4473 / 1000000, 0, 20447 / 10000000, 8⟩
private theorem bound053 : Range (313 / 5760) (157 / 2880) := by
  simpa [cell053] using (cell053.scaled (by decide +kernel))

private def cell054 : G38Cell := ⟨157 / 2880, 629 / 11520, 73451 / 10000000, 4427 / 1000000, 0, 4943 / 2500000, 8⟩
private theorem bound054 : Range (157 / 2880) (629 / 11520) := by
  simpa [cell054] using (cell054.scaled (by decide +kernel))

private def cell055 : G38Cell := ⟨629 / 11520, 7 / 128, 14677 / 2000000, 43811 / 10000000, 0, 19097 / 10000000, 8⟩
private theorem bound055 : Range (629 / 11520) (7 / 128) := by
  simpa [cell055] using (cell055.scaled (by decide +kernel))

private def cell056 : G38Cell := ⟨7 / 128, 79 / 1440, 36659 / 5000000, 10723 / 2500000, 0, 2373 / 1250000, 8⟩
private theorem bound056 : Range (7 / 128) (79 / 1440) := by
  simpa [cell056] using (cell056.scaled (by decide +kernel))

private def cell057 : G38Cell := ⟨79 / 1440, 53 / 960, 18331 / 2500000, 41053 / 10000000, 0, 19133 / 10000000, 8⟩
private theorem bound057 : Range (79 / 1440) (53 / 960) := by
  simpa [cell057] using (cell057.scaled (by decide +kernel))

private def cell058 : G38Cell := ⟨53 / 960, 1 / 18, 14757 / 2000000, 7843 / 2000000, 0, 4947 / 2500000, 8⟩
private theorem bound058 : Range (53 / 960) (1 / 18) := by
  simpa [cell058] using (cell058.scaled (by decide +kernel))

private def cell059 : G38Cell := ⟨1 / 18, 251 / 4500, 463 / 62500, 38039 / 10000000, 0, 5059 / 2500000, 8⟩
private theorem bound059 : Range (1 / 18) (251 / 4500) := by
  simpa [cell059] using (cell059.scaled (by decide +kernel))

private def cell060 : G38Cell := ⟨251 / 4500, 7 / 125, 119 / 16000, 18431 / 5000000, 0, 18989 / 10000000, 8⟩
private theorem bound060 : Range (251 / 4500) (7 / 125) := by
  simpa [cell060] using (cell060.scaled (by decide +kernel))

/-- The consecutive G38 cells cover the scales below the four-window FixedLarge proof. -/
theorem g38_scaled : Range (2 / 45) (7 / 125) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (161 / 3600) with h | h
  · exact ⟨_, _, hlo, h, bound000⟩
  replace hlo := h.le
  rcases le_or_gt a (323 / 7200) with h | h
  · exact ⟨_, _, hlo, h, bound001⟩
  replace hlo := h.le
  rcases le_or_gt a (647 / 14400) with h | h
  · exact ⟨_, _, hlo, h, bound002⟩
  replace hlo := h.le
  rcases le_or_gt a (259 / 5760) with h | h
  · exact ⟨_, _, hlo, h, bound003⟩
  replace hlo := h.le
  rcases le_or_gt a (9 / 200) with h | h
  · exact ⟨_, _, hlo, h, bound004⟩
  replace hlo := h.le
  rcases le_or_gt a (649 / 14400) with h | h
  · exact ⟨_, _, hlo, h, bound005⟩
  replace hlo := h.le
  rcases le_or_gt a (13 / 288) with h | h
  · exact ⟨_, _, hlo, h, bound006⟩
  replace hlo := h.le
  rcases le_or_gt a (163 / 3600) with h | h
  · exact ⟨_, _, hlo, h, bound007⟩
  replace hlo := h.le
  rcases le_or_gt a (41 / 900) with h | h
  · exact ⟨_, _, hlo, h, bound008⟩
  replace hlo := h.le
  rcases le_or_gt a (11 / 240) with h | h
  · exact ⟨_, _, hlo, h, bound009⟩
  replace hlo := h.le
  rcases le_or_gt a (661 / 14400) with h | h
  · exact ⟨_, _, hlo, h, bound010⟩
  replace hlo := h.le
  rcases le_or_gt a (331 / 7200) with h | h
  · exact ⟨_, _, hlo, h, bound011⟩
  replace hlo := h.le
  rcases le_or_gt a (83 / 1800) with h | h
  · exact ⟨_, _, hlo, h, bound012⟩
  replace hlo := h.le
  rcases le_or_gt a (167 / 3600) with h | h
  · exact ⟨_, _, hlo, h, bound013⟩
  replace hlo := h.le
  rcases le_or_gt a (67 / 1440) with h | h
  · exact ⟨_, _, hlo, h, bound014⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 150) with h | h
  · exact ⟨_, _, hlo, h, bound015⟩
  replace hlo := h.le
  rcases le_or_gt a (3 / 64) with h | h
  · exact ⟨_, _, hlo, h, bound016⟩
  replace hlo := h.le
  rcases le_or_gt a (451 / 9600) with h | h
  · exact ⟨_, _, hlo, h, bound017⟩
  replace hlo := h.le
  rcases le_or_gt a (113 / 2400) with h | h
  · exact ⟨_, _, hlo, h, bound018⟩
  replace hlo := h.le
  rcases le_or_gt a (151 / 3200) with h | h
  · exact ⟨_, _, hlo, h, bound019⟩
  replace hlo := h.le
  rcases le_or_gt a (227 / 4800) with h | h
  · exact ⟨_, _, hlo, h, bound020⟩
  replace hlo := h.le
  rcases le_or_gt a (91 / 1920) with h | h
  · exact ⟨_, _, hlo, h, bound021⟩
  replace hlo := h.le
  rcases le_or_gt a (19 / 400) with h | h
  · exact ⟨_, _, hlo, h, bound022⟩
  replace hlo := h.le
  rcases le_or_gt a (457 / 9600) with h | h
  · exact ⟨_, _, hlo, h, bound023⟩
  replace hlo := h.le
  rcases le_or_gt a (229 / 4800) with h | h
  · exact ⟨_, _, hlo, h, bound024⟩
  replace hlo := h.le
  rcases le_or_gt a (153 / 3200) with h | h
  · exact ⟨_, _, hlo, h, bound025⟩
  replace hlo := h.le
  rcases le_or_gt a (23 / 480) with h | h
  · exact ⟨_, _, hlo, h, bound026⟩
  replace hlo := h.le
  rcases le_or_gt a (461 / 9600) with h | h
  · exact ⟨_, _, hlo, h, bound027⟩
  replace hlo := h.le
  rcases le_or_gt a (923 / 19200) with h | h
  · exact ⟨_, _, hlo, h, bound028⟩
  replace hlo := h.le
  rcases le_or_gt a (77 / 1600) with h | h
  · exact ⟨_, _, hlo, h, bound029⟩
  replace hlo := h.le
  rcases le_or_gt a (37 / 768) with h | h
  · exact ⟨_, _, hlo, h, bound030⟩
  replace hlo := h.le
  rcases le_or_gt a (463 / 9600) with h | h
  · exact ⟨_, _, hlo, h, bound031⟩
  replace hlo := h.le
  rcases le_or_gt a (29 / 600) with h | h
  · exact ⟨_, _, hlo, h, bound032⟩
  replace hlo := h.le
  rcases le_or_gt a (31 / 640) with h | h
  · exact ⟨_, _, hlo, h, bound033⟩
  replace hlo := h.le
  rcases le_or_gt a (233 / 4800) with h | h
  · exact ⟨_, _, hlo, h, bound034⟩
  replace hlo := h.le
  rcases le_or_gt a (467 / 9600) with h | h
  · exact ⟨_, _, hlo, h, bound035⟩
  replace hlo := h.le
  rcases le_or_gt a (39 / 800) with h | h
  · exact ⟨_, _, hlo, h, bound036⟩
  replace hlo := h.le
  rcases le_or_gt a (469 / 9600) with h | h
  · exact ⟨_, _, hlo, h, bound037⟩
  replace hlo := h.le
  rcases le_or_gt a (47 / 960) with h | h
  · exact ⟨_, _, hlo, h, bound038⟩
  replace hlo := h.le
  rcases le_or_gt a (157 / 3200) with h | h
  · exact ⟨_, _, hlo, h, bound039⟩
  replace hlo := h.le
  rcases le_or_gt a (59 / 1200) with h | h
  · exact ⟨_, _, hlo, h, bound040⟩
  replace hlo := h.le
  rcases le_or_gt a (79 / 1600) with h | h
  · exact ⟨_, _, hlo, h, bound041⟩
  replace hlo := h.le
  rcases le_or_gt a (119 / 2400) with h | h
  · exact ⟨_, _, hlo, h, bound042⟩
  replace hlo := h.le
  rcases le_or_gt a (1 / 20) with h | h
  · exact ⟨_, _, hlo, h, bound043⟩
  replace hlo := h.le
  rcases le_or_gt a (37 / 720) with h | h
  · exact ⟨_, _, hlo, h, bound044⟩
  replace hlo := h.le
  rcases le_or_gt a (5 / 96) with h | h
  · exact ⟨_, _, hlo, h, bound045⟩
  replace hlo := h.le
  rcases le_or_gt a (151 / 2880) with h | h
  · exact ⟨_, _, hlo, h, bound046⟩
  replace hlo := h.le
  rcases le_or_gt a (19 / 360) with h | h
  · exact ⟨_, _, hlo, h, bound047⟩
  replace hlo := h.le
  rcases le_or_gt a (17 / 320) with h | h
  · exact ⟨_, _, hlo, h, bound048⟩
  replace hlo := h.le
  rcases le_or_gt a (77 / 1440) with h | h
  · exact ⟨_, _, hlo, h, bound049⟩
  replace hlo := h.le
  rcases le_or_gt a (31 / 576) with h | h
  · exact ⟨_, _, hlo, h, bound050⟩
  replace hlo := h.le
  rcases le_or_gt a (13 / 240) with h | h
  · exact ⟨_, _, hlo, h, bound051⟩
  replace hlo := h.le
  rcases le_or_gt a (313 / 5760) with h | h
  · exact ⟨_, _, hlo, h, bound052⟩
  replace hlo := h.le
  rcases le_or_gt a (157 / 2880) with h | h
  · exact ⟨_, _, hlo, h, bound053⟩
  replace hlo := h.le
  rcases le_or_gt a (629 / 11520) with h | h
  · exact ⟨_, _, hlo, h, bound054⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 128) with h | h
  · exact ⟨_, _, hlo, h, bound055⟩
  replace hlo := h.le
  rcases le_or_gt a (79 / 1440) with h | h
  · exact ⟨_, _, hlo, h, bound056⟩
  replace hlo := h.le
  rcases le_or_gt a (53 / 960) with h | h
  · exact ⟨_, _, hlo, h, bound057⟩
  replace hlo := h.le
  rcases le_or_gt a (1 / 18) with h | h
  · exact ⟨_, _, hlo, h, bound058⟩
  replace hlo := h.le
  rcases le_or_gt a (251 / 4500) with h | h
  · exact ⟨_, _, hlo, h, bound059⟩
  replace hlo := h.le
  exact ⟨_, _, hlo, hhi, bound060⟩

end Erdos361.Row0Ranges
