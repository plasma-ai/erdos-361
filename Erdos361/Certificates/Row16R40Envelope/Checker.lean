module

public import Erdos361.Certificates.Kernel

/-! # Exact occupation envelopes for the Row 16 R40 prefix and triple checks -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Envelope

/-- The decreasing word lengths, holding at one past the end of the mesh. -/
def word (m j : ℕ) : ℕ := max 1 (m - j)

/-- Each mesh point is the next complementary-budget threshold, clipped at the cutoff. -/
def point (u B : NQ) (m i : ℕ) : NQ :=
  if i = 0 then NQ.ofNat 0 else u.min (B.divNat (word m (i - 1)))

/-- An eligible stabilizer kernel contributing to the occupancy count. -/
def kernelOK (e b f : ℕ) : Bool := (e % f == 0) && !(b % (e / f) == 0)

/-- The cardinality cap at the relevant word length. -/
def occupancy (e b k h : ℕ) : ℕ :=
  ((List.range' 1 k).filter (kernelOK e b)).foldr
    (fun f q => max (f * (1 + (k / f - 1) / h)) q) 0

/-- Add the kernel cardinality cap times the width of each rectangle. -/
def score (e b k m : ℕ) (u B : NQ) : NQ :=
  ((List.range m).map fun j =>
    NQ.nsmul (occupancy e b k (word m j)) ((point u B m (j + 1)).tsub (point u B m j))).foldr
      NQ.add (NQ.ofNat 0)

end Erdos361.Certificates.Row16R40Envelope
