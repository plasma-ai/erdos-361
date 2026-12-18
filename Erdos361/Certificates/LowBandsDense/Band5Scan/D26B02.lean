module

public import Erdos361.Certificates.LowBandsDense.Band5PrefixBlocks
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0007
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0008
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0010
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0011
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0013
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0014
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0015
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0017
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0018
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0020
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0021
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0023
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0025
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0026
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0028
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0029
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0031
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0032
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0033
import Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02.B0035
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02

open Band5FastEnumeration

theorem checked (r : ℕ) (hr : r < 26) :
    checkPrefix 26 2 r [] = true := by
  have hle : r ≤ 25 := Nat.le_of_lt_succ hr
  interval_cases r
  · exact checkPrefix_root_of_visit check00065
  · exact checkPrefix_root_of_visit check00066
  · exact checkPrefix_root_of_visit check00075
  · exact checkPrefix_root_of_visit check00093
  · exact checkPrefix_root_of_visit check00102
  · exact checkPrefix_root_of_visit check00113
  · exact checkPrefix_root_of_visit check00122
  · exact checkPrefix_root_of_visit check00123
  · exact checkPrefix_root_of_visit check00132
  · exact checkPrefix_root_of_visit check00145
  · exact checkPrefix_root_of_visit check00152
  · exact checkPrefix_root_of_visit check00163
  · exact checkPrefix_root_of_visit check00170
  · exact checkPrefix_root_of_visit check00190
  · exact checkPrefix_root_of_visit check00191
  · exact checkPrefix_root_of_visit check00207
  · exact checkPrefix_root_of_visit check00208
  · exact checkPrefix_root_of_visit check00221
  · exact checkPrefix_root_of_visit check00222
  · exact checkPrefix_root_of_visit check00233
  · exact checkPrefix_root_of_visit check00234
  · exact checkPrefix_root_of_visit check00245
  · exact checkPrefix_root_of_visit check00256
  · exact checkPrefix_root_of_visit check00267
  · exact checkPrefix_root_of_visit check00274
  · exact checkPrefix_root_of_visit check00288

end Erdos361.Certificates.LowBandsDense.Band5Scan.D26B02
