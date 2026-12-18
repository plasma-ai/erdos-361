module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0002
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0003
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0004
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0005
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0006
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0007
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0008
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0009
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0010
import Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01.B0011
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01

open Band5FastEnumeration

theorem checked (r : ℕ) (hr : r < 23) :
    checkPrefix 23 1 r [] = true := by
  have hle : r ≤ 22 := Nat.le_of_lt_succ hr
  interval_cases r
  · exact checkPrefix_root_of_visit check00021
  · exact checkPrefix_root_of_visit check00026
  · exact checkPrefix_root_of_visit check00031
  · exact checkPrefix_root_of_visit check00032
  · exact checkPrefix_root_of_visit check00037
  · exact checkPrefix_root_of_visit check00042
  · exact checkPrefix_root_of_visit check00043
  · exact checkPrefix_root_of_visit check00048
  · exact checkPrefix_root_of_visit check00049
  · exact checkPrefix_root_of_visit check00054
  · exact checkPrefix_root_of_visit check00059
  · exact checkPrefix_root_of_visit check00064
  · exact checkPrefix_root_of_visit check00065
  · exact checkPrefix_root_of_visit check00070
  · exact checkPrefix_root_of_visit check00071
  · exact checkPrefix_root_of_visit check00076
  · exact checkPrefix_root_of_visit check00081
  · exact checkPrefix_root_of_visit check00086
  · exact checkPrefix_root_of_visit check00091
  · exact checkPrefix_root_of_visit check00096
  · exact checkPrefix_root_of_visit check00101
  · exact checkPrefix_root_of_visit check00106
  · exact checkPrefix_root_of_visit check00107

end Erdos361.Certificates.LowBandsDense.Band5Scan.D23B01
