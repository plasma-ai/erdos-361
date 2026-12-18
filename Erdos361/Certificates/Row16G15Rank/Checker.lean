module

public import Erdos361.Certificates.Row16R40Envelope.Checker

/-! # Exact affine endpoint checks for the finite half-pair ranks -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Rank

/-- The sum of the label widths at unit cutoff and complementary budget two. -/
def unitScore (e : ℕ) : NQ :=
  let m := (e + 1) / 2
  Row16R40Envelope.score e 60 m m (NQ.ofNat 1) (NQ.ofNat 2)

/-- A rescaled width bound at one endpoint of the ordinary half-pair cutoff range. -/
def unitOK (e : ℕ) (s : NQ) : Bool :=
  (s.mul (unitScore e)).lt ((NQ.ofFrac e 7).mul ((NQ.nsmul 2 s).tsub (NQ.ofFrac 1 6)))

end Erdos361.Certificates.Row16G15Rank
