module

public import Erdos361.UpperBound.Rows.Row0.OrdinaryCells
public import Erdos361.UpperBound.Rows.Row0Ranges.Main
import Mathlib.Tactic.NormNum
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch00
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch01
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch02
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch03
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch04
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch05
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch06
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch07
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch08
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch09
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch10
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch11
import Erdos361.UpperBound.Rows.Row0.OrdinaryLowerCells.Batch12

/-! # Ordinary window cells for the lower central range -/

@[expose] public section

namespace Erdos361.Row0

open Row0Ranges (Range)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

open OrdinaryLowerCells

theorem ordinaryLower : Range (11 / 1000) (1 / 42) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (199 / 18000) with h | h
  · exact ⟨11 / 1000, 199 / 18000, hlo, h, cell000⟩
  replace hlo := h.le
  rcases le_or_gt a (1 / 90) with h | h
  · exact ⟨199 / 18000, 1 / 90, hlo, h, cell001⟩
  replace hlo := h.le
  rcases le_or_gt a (9 / 800) with h | h
  · exact ⟨1 / 90, 9 / 800, hlo, h, cell002⟩
  replace hlo := h.le
  rcases le_or_gt a (163 / 14400) with h | h
  · exact ⟨9 / 800, 163 / 14400, hlo, h, cell003⟩
  replace hlo := h.le
  rcases le_or_gt a (41 / 3600) with h | h
  · exact ⟨163 / 14400, 41 / 3600, hlo, h, cell004⟩
  replace hlo := h.le
  rcases le_or_gt a (329 / 28800) with h | h
  · exact ⟨41 / 3600, 329 / 28800, hlo, h, cell005⟩
  replace hlo := h.le
  rcases le_or_gt a (11 / 960) with h | h
  · exact ⟨329 / 28800, 11 / 960, hlo, h, cell006⟩
  replace hlo := h.le
  rcases le_or_gt a (661 / 57600) with h | h
  · exact ⟨11 / 960, 661 / 57600, hlo, h, cell007⟩
  replace hlo := h.le
  rcases le_or_gt a (331 / 28800) with h | h
  · exact ⟨661 / 57600, 331 / 28800, hlo, h, cell008⟩
  replace hlo := h.le
  rcases le_or_gt a (221 / 19200) with h | h
  · exact ⟨331 / 28800, 221 / 19200, hlo, h, cell009⟩
  replace hlo := h.le
  rcases le_or_gt a (83 / 7200) with h | h
  · exact ⟨221 / 19200, 83 / 7200, hlo, h, cell010⟩
  replace hlo := h.le
  rcases le_or_gt a (167 / 14400) with h | h
  · exact ⟨83 / 7200, 167 / 14400, hlo, h, cell011⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 600) with h | h
  · exact ⟨167 / 14400, 7 / 600, hlo, h, cell012⟩
  replace hlo := h.le
  rcases le_or_gt a (357 / 30400) with h | h
  · exact ⟨7 / 600, 357 / 30400, hlo, h, cell013⟩
  replace hlo := h.le
  rcases le_or_gt a (539 / 45600) with h | h
  · exact ⟨357 / 30400, 539 / 45600, hlo, h, cell014⟩
  replace hlo := h.le
  rcases le_or_gt a (721 / 60800) with h | h
  · exact ⟨539 / 45600, 721 / 60800, hlo, h, cell015⟩
  replace hlo := h.le
  rcases le_or_gt a (217 / 18240) with h | h
  · exact ⟨721 / 60800, 217 / 18240, hlo, h, cell016⟩
  replace hlo := h.le
  rcases le_or_gt a (91 / 7600) with h | h
  · exact ⟨217 / 18240, 91 / 7600, hlo, h, cell017⟩
  replace hlo := h.le
  rcases le_or_gt a (1099 / 91200) with h | h
  · exact ⟨91 / 7600, 1099 / 91200, hlo, h, cell018⟩
  replace hlo := h.le
  rcases le_or_gt a (553 / 45600) with h | h
  · exact ⟨1099 / 91200, 553 / 45600, hlo, h, cell019⟩
  replace hlo := h.le
  rcases le_or_gt a (371 / 30400) with h | h
  · exact ⟨553 / 45600, 371 / 30400, hlo, h, cell020⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 570) with h | h
  · exact ⟨371 / 30400, 7 / 570, hlo, h, cell021⟩
  replace hlo := h.le
  rcases le_or_gt a (511 / 41040) with h | h
  · exact ⟨7 / 570, 511 / 41040, hlo, h, cell022⟩
  replace hlo := h.le
  rcases le_or_gt a (259 / 20520) with h | h
  · exact ⟨511 / 41040, 259 / 20520, hlo, h, cell023⟩
  replace hlo := h.le
  rcases le_or_gt a (1043 / 82080) with h | h
  · exact ⟨259 / 20520, 1043 / 82080, hlo, h, cell024⟩
  replace hlo := h.le
  rcases le_or_gt a (2093 / 164160) with h | h
  · exact ⟨1043 / 82080, 2093 / 164160, hlo, h, cell025⟩
  replace hlo := h.le
  rcases le_or_gt a (35 / 2736) with h | h
  · exact ⟨2093 / 164160, 35 / 2736, hlo, h, cell026⟩
  replace hlo := h.le
  rcases le_or_gt a (1057 / 82080) with h | h
  · exact ⟨35 / 2736, 1057 / 82080, hlo, h, cell027⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 540) with h | h
  · exact ⟨1057 / 82080, 7 / 540, hlo, h, cell028⟩
  replace hlo := h.le
  rcases le_or_gt a (49 / 3672) with h | h
  · exact ⟨7 / 540, 49 / 3672, hlo, h, cell029⟩
  replace hlo := h.le
  rcases le_or_gt a (497 / 36720) with h | h
  · exact ⟨49 / 3672, 497 / 36720, hlo, h, cell030⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 510) with h | h
  · exact ⟨497 / 36720, 7 / 510, hlo, h, cell031⟩
  replace hlo := h.le
  rcases le_or_gt a (91 / 6528) with h | h
  · exact ⟨7 / 510, 91 / 6528, hlo, h, cell032⟩
  replace hlo := h.le
  rcases le_or_gt a (77 / 5440) with h | h
  · exact ⟨91 / 6528, 77 / 5440, hlo, h, cell033⟩
  replace hlo := h.le
  rcases le_or_gt a (469 / 32640) with h | h
  · exact ⟨77 / 5440, 469 / 32640, hlo, h, cell034⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 480) with h | h
  · exact ⟨469 / 32640, 7 / 480, hlo, h, cell035⟩
  replace hlo := h.le
  rcases le_or_gt a (427 / 28800) with h | h
  · exact ⟨7 / 480, 427 / 28800, hlo, h, cell036⟩
  replace hlo := h.le
  rcases le_or_gt a (287 / 19200) with h | h
  · exact ⟨427 / 28800, 287 / 19200, hlo, h, cell037⟩
  replace hlo := h.le
  rcases le_or_gt a (217 / 14400) with h | h
  · exact ⟨287 / 19200, 217 / 14400, hlo, h, cell038⟩
  replace hlo := h.le
  rcases le_or_gt a (581 / 38400) with h | h
  · exact ⟨217 / 14400, 581 / 38400, hlo, h, cell039⟩
  replace hlo := h.le
  rcases le_or_gt a (3493 / 230400) with h | h
  · exact ⟨581 / 38400, 3493 / 230400, hlo, h, cell040⟩
  replace hlo := h.le
  rcases le_or_gt a (35 / 2304) with h | h
  · exact ⟨3493 / 230400, 35 / 2304, hlo, h, cell041⟩
  replace hlo := h.le
  rcases le_or_gt a (1757 / 115200) with h | h
  · exact ⟨35 / 2304, 1757 / 115200, hlo, h, cell042⟩
  replace hlo := h.le
  rcases le_or_gt a (49 / 3200) with h | h
  · exact ⟨1757 / 115200, 49 / 3200, hlo, h, cell043⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 450) with h | h
  · exact ⟨49 / 3200, 7 / 450, hlo, h, cell044⟩
  replace hlo := h.le
  rcases le_or_gt a (19 / 1200) with h | h
  · exact ⟨7 / 450, 19 / 1200, hlo, h, cell045⟩
  replace hlo := h.le
  rcases le_or_gt a (29 / 1800) with h | h
  · exact ⟨19 / 1200, 29 / 1800, hlo, h, cell046⟩
  replace hlo := h.le
  rcases le_or_gt a (59 / 3600) with h | h
  · exact ⟨29 / 1800, 59 / 3600, hlo, h, cell047⟩
  replace hlo := h.le
  rcases le_or_gt a (1 / 60) with h | h
  · exact ⟨59 / 3600, 1 / 60, hlo, h, cell048⟩
  replace hlo := h.le
  rcases le_or_gt a (53 / 3120) with h | h
  · exact ⟨1 / 60, 53 / 3120, hlo, h, cell049⟩
  replace hlo := h.le
  rcases le_or_gt a (107 / 6240) with h | h
  · exact ⟨53 / 3120, 107 / 6240, hlo, h, cell050⟩
  replace hlo := h.le
  rcases le_or_gt a (9 / 520) with h | h
  · exact ⟨107 / 6240, 9 / 520, hlo, h, cell051⟩
  replace hlo := h.le
  rcases le_or_gt a (109 / 6240) with h | h
  · exact ⟨9 / 520, 109 / 6240, hlo, h, cell052⟩
  replace hlo := h.le
  rcases le_or_gt a (11 / 624) with h | h
  · exact ⟨109 / 6240, 11 / 624, hlo, h, cell053⟩
  replace hlo := h.le
  rcases le_or_gt a (37 / 2080) with h | h
  · exact ⟨11 / 624, 37 / 2080, hlo, h, cell054⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 390) with h | h
  · exact ⟨37 / 2080, 7 / 390, hlo, h, cell055⟩
  replace hlo := h.le
  rcases le_or_gt a (343 / 18720) with h | h
  · exact ⟨7 / 390, 343 / 18720, hlo, h, cell056⟩
  replace hlo := h.le
  rcases le_or_gt a (35 / 1872) with h | h
  · exact ⟨343 / 18720, 35 / 1872, hlo, h, cell057⟩
  replace hlo := h.le
  rcases le_or_gt a (707 / 37440) with h | h
  · exact ⟨35 / 1872, 707 / 37440, hlo, h, cell058⟩
  replace hlo := h.le
  rcases le_or_gt a (119 / 6240) with h | h
  · exact ⟨707 / 37440, 119 / 6240, hlo, h, cell059⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 360) with h | h
  · exact ⟨119 / 6240, 7 / 360, hlo, h, cell060⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 352) with h | h
  · exact ⟨7 / 360, 7 / 352, hlo, h, cell061⟩
  replace hlo := h.le
  rcases le_or_gt a (637 / 31680) with h | h
  · exact ⟨7 / 352, 637 / 31680, hlo, h, cell062⟩
  replace hlo := h.le
  rcases le_or_gt a (161 / 7920) with h | h
  · exact ⟨637 / 31680, 161 / 7920, hlo, h, cell063⟩
  replace hlo := h.le
  rcases le_or_gt a (287 / 14080) with h | h
  · exact ⟨161 / 7920, 287 / 14080, hlo, h, cell064⟩
  replace hlo := h.le
  rcases le_or_gt a (5173 / 253440) with h | h
  · exact ⟨287 / 14080, 5173 / 253440, hlo, h, cell065⟩
  replace hlo := h.le
  rcases le_or_gt a (3451 / 168960) with h | h
  · exact ⟨5173 / 253440, 3451 / 168960, hlo, h, cell066⟩
  replace hlo := h.le
  rcases le_or_gt a (1883 / 92160) with h | h
  · exact ⟨3451 / 168960, 1883 / 92160, hlo, h, cell067⟩
  replace hlo := h.le
  rcases le_or_gt a (259 / 12672) with h | h
  · exact ⟨1883 / 92160, 259 / 12672, hlo, h, cell068⟩
  replace hlo := h.le
  rcases le_or_gt a (217 / 10560) with h | h
  · exact ⟨259 / 12672, 217 / 10560, hlo, h, cell069⟩
  replace hlo := h.le
  rcases le_or_gt a (119 / 5760) with h | h
  · exact ⟨217 / 10560, 119 / 5760, hlo, h, cell070⟩
  replace hlo := h.le
  rcases le_or_gt a (329 / 15840) with h | h
  · exact ⟨119 / 5760, 329 / 15840, hlo, h, cell071⟩
  replace hlo := h.le
  rcases le_or_gt a (133 / 6336) with h | h
  · exact ⟨329 / 15840, 133 / 6336, hlo, h, cell072⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 330) with h | h
  · exact ⟨133 / 6336, 7 / 330, hlo, h, cell073⟩
  replace hlo := h.le
  rcases le_or_gt a (287 / 13200) with h | h
  · exact ⟨7 / 330, 287 / 13200, hlo, h, cell074⟩
  replace hlo := h.le
  rcases le_or_gt a (581 / 26400) with h | h
  · exact ⟨287 / 13200, 581 / 26400, hlo, h, cell075⟩
  replace hlo := h.le
  rcases le_or_gt a (49 / 2200) with h | h
  · exact ⟨581 / 26400, 49 / 2200, hlo, h, cell076⟩
  replace hlo := h.le
  rcases le_or_gt a (301 / 13200) with h | h
  · exact ⟨49 / 2200, 301 / 13200, hlo, h, cell077⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 300) with h | h
  · exact ⟨301 / 13200, 7 / 300, hlo, h, cell078⟩
  replace hlo := h.le
  exact ⟨7 / 300, 1 / 42, hlo, hhi, cell079⟩

end Erdos361.Row0
