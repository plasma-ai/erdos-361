module

public import Erdos361.Certificates.Cert6D.Large

/-! # Large-order rank bands (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Cert6D

/-- The knots and left-endpoint arities of the rank envelope. -/
def rankBands : List Band := [
  ⟨⟨1, 8⟩, 0⟩, ⟨⟨2, 16⟩, 8⟩, ⟨⟨2, 12⟩, 6⟩, ⟨⟨2, 10⟩, 5⟩, ⟨⟨2, 8⟩, 4⟩, ⟨⟨3, 10⟩, 3⟩, ⟨⟨5, 17⟩, 2⟩
  ]

/-- The large-order bands pass at cell `K1`. -/
theorem rankBandsK1_ok :
    bandsOK ⟨1681, 405404⟩ ⟨9, 19⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The large-order bands pass at cell `K2`. -/
theorem rankBandsK2_ok :
    bandsOK ⟨1, 99⟩ ⟨9, 19⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The large-order bands pass at cell `K3`. -/
theorem rankBandsK3_ok :
    bandsOK ⟨1, 49⟩ ⟨91, 199⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The large-order bands pass at cell `K4`. -/
theorem rankBandsK4_ok :
    bandsOK ⟨3, 99⟩ ⟨91, 199⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

end Erdos361.Certificates.Cert6D
