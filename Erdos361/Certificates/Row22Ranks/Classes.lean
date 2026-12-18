module

public import Erdos361.Certificates.Kernel

/-! # The two cutoff endpoints and nine classes of the ramp rank bounds -/

@[expose] public section

namespace Erdos361.Certificates.Row22Ranks

/-- The left cutoff and its ramp target. -/
def leftCutoff : NQ := ⟨91, 239⟩

def leftTarget : NQ := ⟨1, 11⟩

/-- The right cutoff and its ramp target. -/
def rightCutoff : NQ := ⟨27, 69⟩

def rightTarget : NQ := ⟨3, 34⟩

/-- Each class gives the minimum scale and the tail height. -/
def rankClasses : List (NQ × NQ) := [
  (⟨0, 0⟩, ⟨5, 11⟩), (⟨1, 399⟩, ⟨21, 49⟩), (⟨1, 199⟩, ⟨43, 99⟩),
  (⟨1, 99⟩, ⟨87, 199⟩), (⟨3, 199⟩, ⟨89, 199⟩), (⟨1, 49⟩, ⟨9, 19⟩),
  (⟨1, 39⟩, ⟨23, 49⟩), (⟨3, 99⟩, ⟨93, 199⟩), (⟨1, 31⟩, ⟨15, 31⟩)]

end Erdos361.Certificates.Row22Ranks
