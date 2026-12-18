module

public import Erdos361.Certificates.Row16R40Rates.Checker

/-! # Checked pure projected rates for the R40 trim -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Rates

open Row15Rates (Rate)

/-- A pure projected rate and its first analytic quotient order, in arity order. -/
def records : List Rate := [
  ⟨⟨10, 28⟩, 29⟩,
  ⟨⟨3, 10⟩, 11⟩,
  ⟨⟨1, 3⟩, 12⟩,
  ⟨⟨2, 8⟩, 9⟩,
  ⟨⟨3, 15⟩, 16⟩,
  ⟨⟨2, 10⟩, 11⟩,
  ⟨⟨2, 10⟩, 11⟩,
  ⟨⟨2, 12⟩, 13⟩,
  ⟨⟨2, 12⟩, 13⟩,
  ⟨⟨1, 6⟩, 13⟩,
  ⟨⟨1, 6⟩, 13⟩,
  ⟨⟨1, 6⟩, 11⟩,
  ⟨⟨1, 6⟩, 12⟩]

/-- All thirteen finite low-order blocks and their analytic joins pass. -/
theorem records_ok : allOK records = true := by decide +kernel

end Erdos361.Certificates.Row16R40Rates
