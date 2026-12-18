module

public import Erdos361.Certificates.Order4.Checker
public import Mathlib.Data.Fin.VecNotation

/-! # Generated data for the order-seven and order-nine checks -/

@[expose] public section

namespace Erdos361.Certificates.Order4

/-- Order-seven supports and label hitting lengths. -/
def sevenData : Fin 4 → Support := ![
  ⟨1, 2, ![⟨1, 6, 4⟩, ⟨2, 3, 2⟩, ⟨3, 2, 2⟩]⟩,
  ⟨1, 4, ![⟨1, 6, 2⟩, ⟨3, 2, 2⟩, ⟨4, 5, 3⟩]⟩,
  ⟨2, 5, ![⟨2, 3, 2⟩, ⟨3, 2, 2⟩, ⟨5, 4, 3⟩]⟩,
  ⟨4, 5, ![⟨3, 2, 2⟩, ⟨4, 5, 2⟩, ⟨5, 4, 3⟩]⟩]

/-- The order-seven table is complete and its entries pass their checks. -/
theorem sevenData_ok : censusOK sevenData = true := by decide +kernel

/-- The label entries of every order-seven support are distinct. -/
theorem sevenDistinct_ok : distinctOK sevenData = true := by decide +kernel

/-- The two late pairs land in the reflected support. -/
theorem sevenLate_ok : (latePairOK (sevenData 1) 0 2 && latePairOK (sevenData 3) 1 2) = true := by
  decide +kernel

/-- Order-nine cutoff gates for zero through four nonzero labels. -/
def nineData : List RankHigh.Gate := [
  ⟨⟨5, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 19⟩, ⟨0, 0⟩, ⟨1, 4⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨77, 59⟩, ⟨8, 14⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨59, 19⟩, ⟨6, 4⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨19, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩]

/-- The five order-nine cutoff gates hold at both endpoints. -/
theorem nineData_ok : nineData.all (RankHigh.Gate.check ⟨1, 2⟩ ⟨2, 4⟩) = true := by
  decide +kernel

end Erdos361.Certificates.Order4
