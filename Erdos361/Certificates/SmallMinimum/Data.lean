module

public import Erdos361.Certificates.RankHigh.Checker

/-! # Generated endpoint check for the small-minimum saving -/

@[expose] public section

namespace Erdos361.Certificates.SmallMinimum

/-- The benchmark minus the reverse-pair bound and its uniform saving. -/
def savingGate : RankHigh.Gate :=
  ⟨⟨4, 34⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨18, 384⟩⟩

/-- Both endpoints of the closed upper-cutoff interval pass the saving gate. -/
theorem savingGate_ok : savingGate.check ⟨9, 21⟩ ⟨17, 35⟩ = true := by
  decide +kernel

end Erdos361.Certificates.SmallMinimum
