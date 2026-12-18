module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0001
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0006
import Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02.B0007
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02

open Band5FastEnumeration

theorem checked (r : ℕ) (hr : r < 22) :
    checkPrefix 22 2 r [] = true := by
  have hle : r ≤ 21 := Nat.le_of_lt_succ hr
  interval_cases r
  · exact checkPrefix_root_of_visit check00010
  · exact checkPrefix_root_of_visit check00011
  · exact checkPrefix_root_of_visit check00012
  · exact checkPrefix_root_of_visit check00013
  · exact checkPrefix_root_of_visit check00014
  · exact checkPrefix_root_of_visit check00015
  · exact checkPrefix_root_of_visit check00016
  · exact checkPrefix_root_of_visit check00021
  · exact checkPrefix_root_of_visit check00022
  · exact checkPrefix_root_of_visit check00023
  · exact checkPrefix_root_of_visit check00024
  · exact checkPrefix_root_of_visit check00029
  · exact checkPrefix_root_of_visit check00030
  · exact checkPrefix_root_of_visit check00031
  · exact checkPrefix_root_of_visit check00032
  · exact checkPrefix_root_of_visit check00037
  · exact checkPrefix_root_of_visit check00038
  · exact checkPrefix_root_of_visit check00039
  · exact checkPrefix_root_of_visit check00040
  · exact checkPrefix_root_of_visit check00041
  · exact checkPrefix_root_of_visit check00042
  · exact checkPrefix_root_of_visit check00043

end Erdos361.Certificates.LowBandsDense.Band5Scan.D22B02
