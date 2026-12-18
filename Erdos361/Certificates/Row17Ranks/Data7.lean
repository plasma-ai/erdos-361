module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 403 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 403. -/
def chunk7 : List OrderRecord := [
  ⟨216, 24⟩,
  ⟨224, 60⟩,
  ⟨221, 30⟩,
  ⟨205, 1330053444720⟩,
  ⟨206, 985320⟩,
  ⟨235, 12⟩,
  ⟨209, 568260⟩,
  ⟨209, 57960⟩,
  ⟨210, 974053080⟩,
  ⟨211, 38903042984485680⟩,
  ⟨234, 60⟩,
  ⟨224, 120⟩,
  ⟨243, 12⟩,
  ⟨233, 210⟩,
  ⟨216, 1139458320⟩,
  ⟨217, 10623114843541200⟩,
  ⟨224, 840⟩,
  ⟨229, 1980⟩,
  ⟨220, 86133247200⟩,
  ⟨251, 12⟩,
  ⟨222, 116533216800⟩,
  ⟨224, 637560⟩,
  ⟨224, 1266665400⟩,
  ⟨225, 43864520099400⟩,
  ⟨245, 210⟩,
  ⟨227, 68468400⟩,
  ⟨259, 12⟩,
  ⟨229, 1871443894320⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk7_ok : ordersOK 403 chunk7 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
