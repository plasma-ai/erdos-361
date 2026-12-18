module

public import Erdos361.Exact.TenSideClass
import Erdos361.Exact.TenSideHigh
import Erdos361.Exact.TenSideLowest
import Erdos361.Exact.TenSideMid
import Erdos361.Exact.TenSideSmall

/-! # The two transitions between three tenths and eleven thirty-sixths -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem ramp_choice : TenSideRampChoice := by
  intro U S P a s hP hS hl hu ha hb hm
  rcases le_or_gt a (1 / 25) with h | h
  · exact ten_side_small hP hS hl hu ha h hm
  · exact (ten_side_mid hP hS hl hu h hb hm).elim

private theorem switch_choice : TenSideSwitchChoice := by
  intro U S P a hP hS ha hb hm
  rcases le_or_gt a (1 / 25) with h | h
  · exact ten_side_lowest hP hS ha h hm
  · exact ten_side_mid_switch hP hS h hb hm

theorem ten_side_free {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36) :
    TenSideFree s :=
  ten_side_free_of_cases ramp_choice ten_side_high_profile hl hu

theorem ten_side_div {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36) :
    TenSideDiv s :=
  ten_side_div_of_cases switch_choice ten_side_high_profile hl hu

end Erdos361.Reciprocal
