module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 123 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 123. -/
def chunk2 : List OrderRecord := [
  ⟨62, 4620⟩,
  ⟨64, 5460⟩,
  ⟨64, 960960⟩,
  ⟨65, 9240⟩,
  ⟨66, 471240⟩,
  ⟨75, 60⟩,
  ⟨74, 60⟩,
  ⟨69, 57960⟩,
  ⟨70, 2520⟩,
  ⟨71, 2760⟩,
  ⟨77, 30⟩,
  ⟨74, 840⟩,
  ⟨83, 12⟩,
  ⟨75, 34234200⟩,
  ⟨76, 13693680⟩,
  ⟨84, 120⟩,
  ⟨79, 240⟩,
  ⟨79, 1194480⟩,
  ⟨80, 49140⟩,
  ⟨91, 12⟩,
  ⟨82, 19320840⟩,
  ⟨89, 30⟩,
  ⟨84, 471240⟩,
  ⟨90, 84⟩,
  ⟨94, 60⟩,
  ⟨87, 10450440⟩,
  ⟨99, 12⟩,
  ⟨89, 3480⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk2_ok : ordersOK 123 chunk2 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
