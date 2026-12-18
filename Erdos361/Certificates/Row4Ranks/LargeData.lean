module

public import Erdos361.Certificates.Row4Ranks.Classes
public import Erdos361.Certificates.Row4Ranks.Large

/-! # Row 4 large-order rank bands -/

@[expose] public section

namespace Erdos361.Certificates.Row4Ranks

/-- The knots and left-endpoint arities of the large-order envelope. -/
def rankBands : List Band := [
  ⟨⟨1, 8⟩, 0⟩, ⟨⟨2, 16⟩, 8⟩, ⟨⟨2, 12⟩, 6⟩, ⟨⟨3, 18⟩, 5⟩,
  ⟨⟨2, 8⟩, 4⟩, ⟨⟨5, 18⟩, 3⟩, ⟨⟨5, 17⟩, 2⟩]

section Checks

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- The bands pass for the tiny-scale class. -/
theorem rankBandsTiny_ok :
    bandsOK ⟨0, 0⟩ ⟨21, 49⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 0. -/
theorem rankBands0_ok :
    bandsOK ⟨1, 999⟩ ⟨87, 199⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 1. -/
theorem rankBands1_ok :
    bandsOK ⟨1, 399⟩ ⟨7, 15⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 2. -/
theorem rankBands2_ok :
    bandsOK ⟨1, 199⟩ ⟨11, 24⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 3. -/
theorem rankBands3_ok :
    bandsOK ⟨1, 99⟩ ⟨179, 399⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 4. -/
theorem rankBands4_ok :
    bandsOK ⟨3, 199⟩ ⟨91, 199⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 5. -/
theorem rankBands5_ok :
    bandsOK ⟨1, 49⟩ ⟨23, 49⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 6. -/
theorem rankBands6_ok :
    bandsOK ⟨1, 39⟩ ⟨37, 79⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bands pass for window cap cell 7. -/
theorem rankBands7_ok :
    bandsOK ⟨3, 79⟩ ⟨37, 79⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Checks

/-- Every rank class has a passing band check. -/
theorem rankBands_ok {lo C : NQ} (hlC : (lo, C) ∈ rankClasses) :
    bandsOK lo C (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hlC
  rcases hlC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rankBandsTiny_ok
  · exact rankBands0_ok
  · exact rankBands1_ok
  · exact rankBands2_ok
  · exact rankBands3_ok
  · exact rankBands4_ok
  · exact rankBands5_ok
  · exact rankBands6_ok
  · exact rankBands7_ok

end Erdos361.Certificates.Row4Ranks
