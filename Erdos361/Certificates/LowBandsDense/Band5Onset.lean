module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.D8_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D9_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D17_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D18_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D19_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D19_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D22_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D23_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D23_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D24_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D25_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D25_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D26_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D27_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D27_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D29_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D29_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D29_2
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D31_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D31_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D31_2
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D32_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D32_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D33_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D33_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D34_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D36_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D36_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D37_0
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D37_1
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D37_2
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D37_3
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D37_4
public import Erdos361.Certificates.LowBandsDense.Band5Onset.D37_5

/-! # Exact onset bounds for the aperiodic Band 5 join survivors -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

/-- All onset witnesses for the preliminary scan survivors. -/
def entries : List Entry :=
  entries8_0 ++
  entries9_0 ++
  entries17_0 ++
  entries18_0 ++
  entries19_0 ++
  entries19_1 ++
  entries22_0 ++
  entries23_0 ++
  entries23_1 ++
  entries24_0 ++
  entries25_0 ++
  entries25_1 ++
  entries26_0 ++
  entries27_0 ++
  entries27_1 ++
  entries29_0 ++
  entries29_1 ++
  entries29_2 ++
  entries31_0 ++
  entries31_1 ++
  entries31_2 ++
  entries32_0 ++
  entries32_1 ++
  entries33_0 ++
  entries33_1 ++
  entries34_0 ++
  entries36_0 ++
  entries36_1 ++
  entries37_0 ++
  entries37_1 ++
  entries37_2 ++
  entries37_3 ++
  entries37_4 ++
  entries37_5

set_option maxRecDepth 10000 in
/-- The lightweight keys are exactly the dual certificate keys. -/
theorem checkedKeys : entries.map Prod.fst = survivors := by
  rfl

/-- Each entry passes the exact check. -/
theorem checkedEntries : entries.all entryOK = true := by
  simp only [entries, List.all_append, Bool.and_eq_true,
    checked8_0, checked9_0, checked17_0, checked18_0, checked19_0,
    checked19_1, checked22_0, checked23_0, checked23_1, checked24_0,
    checked25_0, checked25_1, checked26_0, checked27_0, checked27_1,
    checked29_0, checked29_1, checked29_2, checked31_0, checked31_1,
    checked31_2, checked32_0, checked32_1, checked33_0, checked33_1,
    checked34_0, checked36_0, checked36_1, checked37_0, checked37_1,
    checked37_2, checked37_3, checked37_4, checked37_5, and_self]

/-- The total scaled density of a surviving case is at most the join target. -/
theorem survivor_bound {d b r mask : ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hm : (d, b, r, mask) ∈ survivors)
    (hp : Physical d b r (labels d mask) a m z) :
    ((labels d mask).map m).sum ≤ (d : ℝ) / 42 := by
  apply bound_of_mem checkedEntries _ hp
  rwa [checkedKeys]

end Erdos361.Certificates.Band5Onset
