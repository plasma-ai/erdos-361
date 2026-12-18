module

public import Erdos361.Certificates.Row16G15Shifted.Checker

/-! # The shifted half-pair cell at the largest minima of the first cutoff strip -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Shifted

/-- The cell with the largest minima in the first cutoff strip. -/
def sample : Cell := ⟨⟨256, 824⟩, ⟨2069, 6599⟩, ⟨57, 799⟩, ⟨17, 199⟩⟩

/-- The cell passes at all fourteen finite shifted orders. -/
theorem sample_ok : (sample.gate && orders.all (fun e => sample.scoreOK e)) = true := by
  decide +kernel

end Erdos361.Certificates.Row16G15Shifted
