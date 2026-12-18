module

public import Erdos361.Certificates.Cert6C.CheckedTable

/-! # Prime-order receivers weakened to the upper cutoff of the Row 23 ramp -/

@[expose] public section

namespace Erdos361.Certificates.Row23PrimeCaps

open Cert6C

/-- The right cutoff endpoint gives upper bounds for all the receiver rows. -/
def rampCutoff : NQ := ⟨71, 167⟩

def rampFloor : NQ := ⟨17, 1999⟩

def rampTail : NQ := ⟨23, 49⟩

/-- The conductor ceilings give these upper bounds for the zero label. -/
def rampZero (e : ℕ) : NQ := if e = 11 then ⟨29, 83⟩ else ⟨61, 167⟩

def rampBound : NQ := ⟨1, 9⟩

abbrev checkRampBlock (e : ℕ) :=
  checkBlockAt e rampCutoff rampFloor rampTail (rampZero e) rampBound true

abbrev checkRampTable (e : ℕ) :=
  checkTableAt e rampCutoff rampFloor rampTail (rampZero e) rampBound true

end Erdos361.Certificates.Row23PrimeCaps
