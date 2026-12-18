module

public import Erdos361.Certificates.Row16R40Envelope.Sound
public import Erdos361.Certificates.Row16R40Triples.Data

/-! # Checked occupancy integrals for the two larger R40 triple orders -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Envelope

open Row16R40Triples (blocks knots)

/-- The complementary budget after the supplied doubled-tail height. -/
def budget (u : NQ) : NQ := (NQ.ofNat 1).tsub ((NQ.ofNat 2).mul u)

/-- The common benchmark at the lower end of a cutoff block. -/
def lowerBound (d : ℕ) (l : NQ) : NQ :=
  (NQ.ofFrac d 7).mul (((NQ.ofNat 2).mul l).tsub (NQ.ofFrac 1 6))

/-- One of the two larger triple orders on one cutoff block. -/
def largeOK (d : ℕ) (l u : NQ) : Bool :=
  let m := (d + 1) / 3
  (score d 1 m m u (budget u)).lt (lowerBound d l)

/-- Both exceptional orders satisfy the bound on all sixteen cutoff blocks. -/
theorem large_ok :
    [23, 26].all (fun d => (blocks knots).all fun block => largeOK d block.1 block.2) = true := by
  decide +kernel

end Erdos361.Certificates.Row16R40Envelope
