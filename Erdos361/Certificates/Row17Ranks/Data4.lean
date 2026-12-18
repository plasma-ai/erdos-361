module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 235 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 235. -/
def chunk4 : List OrderRecord := [
  ⟨119, 2760⟩,
  ⟨119, 10920⟩,
  ⟨120, 27720⟩,
  ⟨121, 3073297827600⟩,
  ⟨134, 60⟩,
  ⟨139, 12⟩,
  ⟨132, 180⟩,
  ⟨125, 568260⟩,
  ⟨126, 1441440⟩,
  ⟨137, 30⟩,
  ⟨134, 360⟩,
  ⟨129, 5005040040⟩,
  ⟨147, 12⟩,
  ⟨144, 60⟩,
  ⟨132, 26860680⟩,
  ⟨134, 49140⟩,
  ⟨134, 637560⟩,
  ⟨135, 422702280⟩,
  ⟨136, 281801520⟩,
  ⟨155, 12⟩,
  ⟨149, 30⟩,
  ⟨139, 4708463760⟩,
  ⟨154, 60⟩,
  ⟨141, 69746236560⟩,
  ⟨142, 1483962480⟩,
  ⟨149, 180⟩,
  ⟨163, 12⟩,
  ⟨152, 360⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk4_ok : ordersOK 235 chunk4 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
