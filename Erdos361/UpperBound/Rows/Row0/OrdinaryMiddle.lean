module

public import Erdos361.UpperBound.Rows.Row0.OrdinaryCells
public import Erdos361.UpperBound.Rows.Row0Ranges.Main
import Mathlib.Tactic.NormNum
import Erdos361.UpperBound.Rows.Row0.OrdinaryMiddleCells.Batch00
import Erdos361.UpperBound.Rows.Row0.OrdinaryMiddleCells.Batch01

/-! # Ordinary window cells for the middle central range -/

@[expose] public section

namespace Erdos361.Row0

open Row0Ranges (Range)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

open OrdinaryMiddleCells

theorem ordinaryMiddle : Range (27 / 1000) (1 / 24) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (661 / 24000) with h | h
  · exact ⟨27 / 1000, 661 / 24000, hlo, h, cell000⟩
  replace hlo := h.le
  rcases le_or_gt a (89 / 3200) with h | h
  · exact ⟨661 / 24000, 89 / 3200, hlo, h, cell001⟩
  replace hlo := h.le
  rcases le_or_gt a (337 / 12000) with h | h
  · exact ⟨89 / 3200, 337 / 12000, hlo, h, cell002⟩
  replace hlo := h.le
  rcases le_or_gt a (229 / 8000) with h | h
  · exact ⟨337 / 12000, 229 / 8000, hlo, h, cell003⟩
  replace hlo := h.le
  rcases le_or_gt a (1387 / 48000) with h | h
  · exact ⟨229 / 8000, 1387 / 48000, hlo, h, cell004⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 240) with h | h
  · exact ⟨1387 / 48000, 7 / 240, hlo, h, cell005⟩
  replace hlo := h.le
  rcases le_or_gt a (29 / 960) with h | h
  · exact ⟨7 / 240, 29 / 960, hlo, h, cell006⟩
  replace hlo := h.le
  rcases le_or_gt a (1 / 32) with h | h
  · exact ⟨29 / 960, 1 / 32, hlo, h, cell007⟩
  replace hlo := h.le
  rcases le_or_gt a (31 / 960) with h | h
  · exact ⟨1 / 32, 31 / 960, hlo, h, cell008⟩
  replace hlo := h.le
  rcases le_or_gt a (1 / 30) with h | h
  · exact ⟨31 / 960, 1 / 30, hlo, h, cell009⟩
  replace hlo := h.le
  rcases le_or_gt a (5 / 144) with h | h
  · exact ⟨1 / 30, 5 / 144, hlo, h, cell010⟩
  replace hlo := h.le
  rcases le_or_gt a (13 / 360) with h | h
  · exact ⟨5 / 144, 13 / 360, hlo, h, cell011⟩
  replace hlo := h.le
  rcases le_or_gt a (53 / 1440) with h | h
  · exact ⟨13 / 360, 53 / 1440, hlo, h, cell012⟩
  replace hlo := h.le
  rcases le_or_gt a (3 / 80) with h | h
  · exact ⟨53 / 1440, 3 / 80, hlo, h, cell013⟩
  replace hlo := h.le
  rcases le_or_gt a (109 / 2880) with h | h
  · exact ⟨3 / 80, 109 / 2880, hlo, h, cell014⟩
  replace hlo := h.le
  rcases le_or_gt a (11 / 288) with h | h
  · exact ⟨109 / 2880, 11 / 288, hlo, h, cell015⟩
  replace hlo := h.le
  rcases le_or_gt a (49 / 1280) with h | h
  · exact ⟨11 / 288, 49 / 1280, hlo, h, cell016⟩
  replace hlo := h.le
  rcases le_or_gt a (883 / 23040) with h | h
  · exact ⟨49 / 1280, 883 / 23040, hlo, h, cell017⟩
  replace hlo := h.le
  rcases le_or_gt a (221 / 5760) with h | h
  · exact ⟨883 / 23040, 221 / 5760, hlo, h, cell018⟩
  replace hlo := h.le
  rcases le_or_gt a (37 / 960) with h | h
  · exact ⟨221 / 5760, 37 / 960, hlo, h, cell019⟩
  replace hlo := h.le
  rcases le_or_gt a (89 / 2304) with h | h
  · exact ⟨37 / 960, 89 / 2304, hlo, h, cell020⟩
  replace hlo := h.le
  rcases le_or_gt a (223 / 5760) with h | h
  · exact ⟨89 / 2304, 223 / 5760, hlo, h, cell021⟩
  replace hlo := h.le
  rcases le_or_gt a (7 / 180) with h | h
  · exact ⟨223 / 5760, 7 / 180, hlo, h, cell022⟩
  replace hlo := h.le
  rcases le_or_gt a (29 / 720) with h | h
  · exact ⟨7 / 180, 29 / 720, hlo, h, cell023⟩
  replace hlo := h.le
  exact ⟨29 / 720, 1 / 24, hlo, hhi, cell024⟩

end Erdos361.Row0
