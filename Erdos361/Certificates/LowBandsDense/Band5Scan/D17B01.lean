module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D17B01.B0000
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D17B01

open Band5FastEnumeration

theorem checked (r : ℕ) (hr : r < 17) :
    checkPrefix 17 1 r [] = true := by
  have hle : r ≤ 16 := Nat.le_of_lt_succ hr
  interval_cases r
  · exact checkPrefix_root_of_visit check00000
  · exact checkPrefix_root_of_visit check00001
  · exact checkPrefix_root_of_visit check00002
  · exact checkPrefix_root_of_visit check00003
  · exact checkPrefix_root_of_visit check00004
  · exact checkPrefix_root_of_visit check00005
  · exact checkPrefix_root_of_visit check00006
  · exact checkPrefix_root_of_visit check00007
  · exact checkPrefix_root_of_visit check00008
  · exact checkPrefix_root_of_visit check00009
  · exact checkPrefix_root_of_visit check00010
  · exact checkPrefix_root_of_visit check00011
  · exact checkPrefix_root_of_visit check00012
  · exact checkPrefix_root_of_visit check00013
  · exact checkPrefix_root_of_visit check00014
  · exact checkPrefix_root_of_visit check00015
  · exact checkPrefix_root_of_visit check00016

end Erdos361.Certificates.LowBandsDense.Band5Scan.D17B01
