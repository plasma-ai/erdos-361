module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 179 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 179. -/
def chunk3 : List OrderRecord := [
  ⟨90, 753480⟩,
  ⟨91, 9763593840⟩,
  ⟨92, 572880⟩,
  ⟨94, 23940⟩,
  ⟨101, 120⟩,
  ⟨107, 60⟩,
  ⟨96, 110880⟩,
  ⟨97, 20798177400⟩,
  ⟨104, 84⟩,
  ⟨99, 30630600⟩,
  ⟨100, 2784600⟩,
  ⟨101, 235620⟩,
  ⟨115, 12⟩,
  ⟨104, 4620⟩,
  ⟨114, 12⟩,
  ⟨113, 90⟩,
  ⟨106, 8814960⟩,
  ⟨107, 2520⟩,
  ⟨109, 9240⟩,
  ⟨123, 12⟩,
  ⟨110, 23030280⟩,
  ⟨118, 24⟩,
  ⟨112, 314954640⟩,
  ⟨124, 60⟩,
  ⟨114, 77636318760⟩,
  ⟨115, 4086122040⟩,
  ⟨131, 60⟩,
  ⟨117, 361441080⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk3_ok : ordersOK 179 chunk3 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
