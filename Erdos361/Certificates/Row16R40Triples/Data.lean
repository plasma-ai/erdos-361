module

public import Erdos361.Certificates.Row16R40Triples.Checker

/-! # Checked cutoff blocks for the small R40 triple supports -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Triples

/-- The consecutive endpoints of the all-sixty R40 cutoff blocks. -/
def knots : List NQ := [
  ⟨31, 119⟩,
  ⟨7, 26⟩,
  ⟨6, 22⟩,
  ⟨5, 18⟩,
  ⟨79, 299⟩,
  ⟨33, 124⟩,
  ⟨53, 199⟩,
  ⟨4, 14⟩,
  ⟨67, 249⟩,
  ⟨269, 999⟩,
  ⟨27, 99⟩,
  ⟨271, 999⟩,
  ⟨34, 124⟩,
  ⟨273, 999⟩,
  ⟨137, 499⟩,
  ⟨11, 39⟩,
  ⟨8, 28⟩]

/-- Every small triple support obeys the geometric bound on all cutoff blocks. -/
theorem data_ok : allOK knots = true := by decide +kernel

end Erdos361.Certificates.Row16R40Triples
