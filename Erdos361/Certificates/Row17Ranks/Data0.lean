module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 11 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 11. -/
def chunk0 : List OrderRecord := [
  ⟨6, 6⟩,
  ⟨7, 84⟩,
  ⟨0, 0⟩,
  ⟨9, 90⟩,
  ⟨10, 60⟩,
  ⟨11, 12⟩,
  ⟨12, 12⟩,
  ⟨13, 5460⟩,
  ⟨14, 60⟩,
  ⟨15, 120⟩,
  ⟨16, 48⟩,
  ⟨17, 30⟩,
  ⟨19, 12⟩,
  ⟨19, 7980⟩,
  ⟨20, 84⟩,
  ⟨21, 4620⟩,
  ⟨22, 1320⟩,
  ⟨24, 60⟩,
  ⟨24, 120⟩,
  ⟨27, 12⟩,
  ⟨26, 360⟩,
  ⟨27, 3780⟩,
  ⟨29, 30⟩,
  ⟨29, 180⟩,
  ⟨30, 120⟩,
  ⟨31, 572880⟩,
  ⟨35, 12⟩,
  ⟨34, 84⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk0_ok : ordersOK 11 chunk0 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
