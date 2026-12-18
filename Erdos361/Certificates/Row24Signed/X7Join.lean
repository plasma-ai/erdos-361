module

public import Erdos361.Certificates.Row24Signed.X7Geometry
public import Erdos361.Certificates.Row24Signed.Unit.Slabs
public import Erdos361.Certificates.Row24Signed.Three.Index
public import Erdos361.Certificates.Row24Signed.ParameterFour.Index
public import Erdos361.Certificates.Row24Signed.Four.Index1
public import Erdos361.Certificates.Row24Signed.Four.Index2

/-! # Common cutoff subdivisions for the lower packing covers -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

structure X7Band where
  sLo : ℚ
  sHi : ℚ
  reduce : ℕ
  wedge : Option ℕ
  unit : ℕ
  three : ℕ
  parameterFour : ℕ
  stepFour : Option (ℕ × ℕ)

def X7Band.within (b : X7Band) (c : Cell) : Bool :=
  decide (c.sLo ≤ b.sLo ∧ b.sHi ≤ c.sHi)

def X7Band.sameRegion (b : X7Band) (lower upper : Line) (s : Slab) : Bool :=
  b.within s.region && decide (s.region.lower = lower ∧ s.region.upper = upper)

def X7Band.archivesOK (b : X7Band) (lower upper : Line) : Bool :=
  let fits := b.sameRegion lower upper
  ((unitRSlabs[b.unit]?).any fits) &&
  ((threeRSlabs[b.three]?).any fits) &&
  ((parameterFourRSlabs[b.parameterFour]?).any fits) &&
  match b.stepFour with
  | none => Nat.blt b.reduce 17
  | some indices =>
    ((fourRSlabs1[indices.1]?).any fits) && ((fourRSlabs2[indices.2]?).any fits)

def X7Band.ok (b : X7Band) : Bool :=
  match x7ReduceCells[b.reduce]? with
  | none => false
  | some c =>
    b.within c && decide (c.lower = (18 / 77, -24 / 77) ∨ c.lower = (-1 / 8, 1 / 2)) &&
    match b.wedge with
    | none => b.archivesOK c.lower c.upper
    | some i =>
      (x7WedgeCells[i]?).any fun w =>
        b.within w && decide (w.lower = c.lower) && b.archivesOK w.upper c.upper

def x7ChainOK (hi : ℚ) : ℚ → List X7Band → Bool
  | lo, [] => decide (lo = hi)
  | lo, b :: bs => decide (lo = b.sLo) && b.ok && x7ChainOK hi b.sHi bs

end Erdos361.Certificates.Row24Signed
