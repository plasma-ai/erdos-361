module

public import Erdos361.Certificates.LiteralConductor.Rows
import Erdos361.Certificates.LiteralConductor.CoverSound
import Erdos361.Certificates.LiteralConductor.Case16_4
import Erdos361.Certificates.LiteralConductor.Case16_8
import Erdos361.Certificates.LiteralConductor.Case18_6
import Erdos361.Certificates.LiteralConductor.Case24_12
import Erdos361.Certificates.LiteralConductor.Case25_5
import Erdos361.Certificates.LiteralConductor.Case27_3
import Erdos361.Certificates.LiteralConductor.Case27_9

/-! # Kernel-backed literal conductor comparison at all five orders -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

/-- The physical, target, reflection and absent-label inequalities bound the total width
by `e/30` in every literal conductor case. -/
theorem literalConductorFinite : LiteralConductorFinite := by
  intro e b _ hcase T h0 hadm z hw
  simp only [literalCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcase
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact checkedCase_sound checkedCase16_4 h0 hadm hw
  · exact checkedCase_sound checkedCase16_8 h0 hadm hw
  · exact checkedCase_sound checkedCase18_6 h0 hadm hw
  · exact checkedCase_sound checkedCase24_12 h0 hadm hw
  · exact checkedCase_sound checkedCase25_5 h0 hadm hw
  · exact checkedCase_sound checkedCase27_3 h0 hadm hw
  · exact checkedCase_sound checkedCase27_9 h0 hadm hw

end Erdos361.Certificates.LiteralConductor
