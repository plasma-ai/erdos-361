module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01.B0000
import Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01.B0001
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01

open Band5FastEnumeration

theorem checked (r : ℕ) (hr : r < 19) :
    checkPrefix 19 1 r [] = true := by
  have hle : r ≤ 18 := Nat.le_of_lt_succ hr
  interval_cases r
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
  · exact checkPrefix_root_of_visit check00017
  · exact checkPrefix_root_of_visit check00018
  · exact checkPrefix_root_of_visit check00019
  · exact checkPrefix_root_of_visit check00020
  · exact checkPrefix_root_of_visit check00021
  · exact checkPrefix_root_of_visit check00022

end Erdos361.Certificates.LowBandsDense.Band5Scan.D19B01
