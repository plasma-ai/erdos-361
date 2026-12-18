module

public import Erdos361.Certificates.Row0Doubled.Large

/-! # Large-order doubled-cap rank bands (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row0Doubled

/-- The knots and left-endpoint arities of the large-order envelope. -/
def rankBands : List Band := [
  ⟨⟨1, 8⟩, 0⟩, ⟨⟨2, 16⟩, 8⟩, ⟨⟨2, 12⟩, 6⟩, ⟨⟨2, 10⟩, 5⟩, ⟨⟨2, 8⟩, 4⟩, ⟨⟨3, 10⟩, 3⟩, ⟨⟨5, 17⟩, 2⟩
  ]

/-- The large-order bands pass. -/
theorem rankBands_ok : bandsOK ⟨0, 0⟩ ⟨7, 14⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Row0Doubled
