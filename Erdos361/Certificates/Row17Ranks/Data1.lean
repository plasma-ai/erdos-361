module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 67 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 67. -/
def chunk1 : List OrderRecord := [
  ⟨34, 21420⟩,
  ⟨35, 132⟩,
  ⟨36, 360⟩,
  ⟨37, 7676760⟩,
  ⟨38, 5460⟩,
  ⟨43, 30⟩,
  ⟨40, 840⟩,
  ⟨44, 60⟩,
  ⟨42, 13860⟩,
  ⟨44, 360⟩,
  ⟨44, 840⟩,
  ⟨45, 57960⟩,
  ⟨51, 12⟩,
  ⟨47, 240⟩,
  ⟨49, 180⟩,
  ⟨49, 9746100⟩,
  ⟨54, 60⟩,
  ⟨51, 6126120⟩,
  ⟨52, 360360⟩,
  ⟨59, 12⟩,
  ⟨54, 83160⟩,
  ⟨55, 175560⟩,
  ⟨56, 23940⟩,
  ⟨57, 1388520⟩,
  ⟨59, 132⟩,
  ⟨64, 12⟩,
  ⟨67, 12⟩,
  ⟨65, 30⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk1_ok : ordersOK 67 chunk1 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
