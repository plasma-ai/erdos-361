module

public import Erdos361.Certificates.Row20Joint.Checker

/-! # Exact affine bounds for translated donor suffixes -/

@[expose] public section

namespace Erdos361.Row20.Joint

open Certificates

/-- Check `offset + slope * a + height * sampled ≤ mass * cap` by cross
multiplying at one scale endpoint. -/
def donorAffineAtOK (sampled a cap : NQ) (offset slope : ℤ) (height mass : ℕ) : Bool :=
  decide ((offset * a.den * sampled.den + slope * a.num * sampled.den +
    (height : ℤ) * sampled.num * a.den) * cap.den ≤
    (mass : ℤ) * cap.num * a.den * sampled.den)

/-- Check the endpoint that maximizes the affine left side over the scale interval. -/
def donorAffineOK (c : Cell) (cap : NQ) (offset slope : ℤ) (height mass : ℕ) : Bool :=
  donorAffineAtOK (sampling c) (if slope ≤ 0 then c.aLo else c.aHi) cap
    offset slope height mass

/-- The sampled endpoint and donor packing bound its mass directly at this product. -/
def donorPackingOK (c : Cell) (i : ℕ) (cap : NQ) (product : ℕ) : Bool :=
  NQ.le (sampling c) (NQ.add (NQ.nsmul (i + 1) c.aLo) (NQ.nsmul product cap))

/-- If the enlarged donor reaches twice the least element throughout the cell,
all arities are compatible. Otherwise use multiples of the step. -/
def donorPeriod (c : Cell) (i d : ℕ) : ℕ :=
  if NQ.le (NQ.nsmul (i + 2) c.aHi) (sampling c) then 1 else d

/-- The least multiple of the arity period at least twice the Lev parameter. -/
def donorFirst (period k : ℕ) : ℕ := period * ((2 * k + period - 1) / period)

/-- Denominator of the Lev endpoint's normalized mass term. -/
def donorMassFactor (d k : ℕ) : ℕ := k * (k + 1) * d

/-- Compare a left Lev endpoint with the enlarged cutoff. -/
def donorLeftOK (c : Cell) (i : ℕ) (cap : NQ) (d k h : ℕ) : Bool :=
  donorAffineOK c cap (-1) ((h : ℤ) - 2 * k * ((i : ℤ) + 1)) (2 * k) (donorMassFactor d k)

/-- Compare the upper endpoint at `h` with packing and with the next left
endpoint. The first alternative uses the next left endpoint alone. -/
def donorSeamOK (c : Cell) (i : ℕ) (cap : NQ) (d k h period : ℕ) : Bool :=
  donorLeftOK c i cap d k (h + period) ||
  donorAffineOK c cap (1 : ℤ) (-(h : ℤ)) 0 (donorMassFactor d k + (h - 2 * k) * (d * k)) ||
  donorAffineOK c cap (4 * (k : ℤ) - h)
    (((h : ℤ) - 2 * k) * ((h : ℤ) + period - 2 * k) - 4 * (k : ℤ) * k) 0
    (h * donorMassFactor d k)

/-- Check all consecutive seams in the compatible arity progression. -/
def donorTypeOK (modulus arityLimit : ℕ) (c : Cell) (i : ℕ) (cap : NQ) (d k : ℕ) : Bool :=
  if donorPackingOK c i cap (d * k) then true else
    let period := donorPeriod c i d
    let first := donorFirst period k
    (modulus % d == 0) && donorLeftOK c i cap d k first &&
      (List.range' first (arityLimit + 1 - first)).all fun h =>
        if (h - first) % period == 0 then donorSeamOK c i cap d k h period else true

/-- Check the global packing cutoff and every smaller positive step and parameter.
The lower scale bound places every seam below the target within the requested limit. -/
def donorPrefixOK (modulus arityLimit : ℕ) (c : Cell) (i : ℕ) (cap : NQ) : Bool :=
  NQ.lt (NQ.ofNat 1) (NQ.nsmul (arityLimit + 1) c.aLo) && donorPackingOK c i cap 20 &&
    (List.range' 1 19).all fun d =>
      (List.range' 1 (19 / d)).all (donorTypeOK modulus arityLimit c i cap d)

/-- Recognize a suffix with no negative columns and a checked constant upper
bound that fits both row costs. -/
def donorRowOKFor (modulus arityLimit : ℕ) (c : Cell) (r : Row) : Bool :=
  match r.pos, r.neg with
  | i :: is, [] =>
    decide (i < c.bins) && ((i :: is) == List.range' i (c.bins - i)) &&
      NQ.le r.costLo r.costHi && donorPrefixOK modulus arityLimit c i r.costLo
  | _, _ => false

/-- The joint rows use multiples of 420 and have seam arities at most 37. -/
abbrev donorRowOK := donorRowOKFor 420 37

end Erdos361.Row20.Joint
