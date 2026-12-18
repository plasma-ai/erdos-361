module

public import Erdos361.Certificates.Row15Rates.Checker

/-! # Generated arity rates and analytic thresholds for Row 15 -/

@[expose] public section

namespace Erdos361.Certificates.Row15Rates

/-- The checked arity records, beginning with arity four. -/
def rateData : List Rate := [
  ⟨⟨3, 10⟩, 11⟩,
  ⟨⟨1, 3⟩, 12⟩,
  ⟨⟨4, 20⟩, 21⟩,
  ⟨⟨3, 15⟩, 16⟩,
  ⟨⟨2, 10⟩, 11⟩,
  ⟨⟨2, 10⟩, 11⟩,
  ⟨⟨2, 12⟩, 13⟩,
  ⟨⟨2, 12⟩, 13⟩,
  ⟨⟨1, 6⟩, 13⟩,
  ⟨⟨1, 6⟩, 13⟩,
  ⟨⟨1, 6⟩, 11⟩,
  ⟨⟨1, 6⟩, 12⟩,
  ⟨⟨1, 6⟩, 11⟩,
  ⟨⟨1, 6⟩, 11⟩,
  ⟨⟨1, 6⟩, 10⟩,
  ⟨⟨1, 6⟩, 10⟩,
  ⟨⟨1, 6⟩, 10⟩]

/-- The record for a supported arity from four through twenty. -/
def rateAt (h : ℕ) : Rate := rateData[h - 4]?.getD ⟨NQ.ofNat 0, 0⟩

/-- The normalized certified support rate of a supported arity. -/
def rho (h : ℕ) : NQ := (rateAt h).cap

/-- The listed rates have the required finite and analytic inequalities. -/
theorem rateData_ok : allOK rateData = true := by decide +kernel

end Erdos361.Certificates.Row15Rates
