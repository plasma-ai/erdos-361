module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 291 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 291. -/
def chunk5 : List OrderRecord := [
  ⟨146, 38984400⟩,
  ⟨147, 150733182600⟩,
  ⟨149, 3480⟩,
  ⟨164, 60⟩,
  ⟨160, 132⟩,
  ⟨171, 12⟩,
  ⟨152, 30630600⟩,
  ⟨154, 572880⟩,
  ⟨154, 22342320⟩,
  ⟨155, 6126120⟩,
  ⟨156, 33153120⟩,
  ⟨157, 65380505430240⟩,
  ⟨179, 12⟩,
  ⟨159, 5271346080⟩,
  ⟨173, 210⟩,
  ⟨161, 4407480⟩,
  ⟨170, 360⟩,
  ⟨174, 84⟩,
  ⟨164, 1580040⟩,
  ⟨187, 12⟩,
  ⟨166, 19321782480⟩,
  ⟨184, 60⟩,
  ⟨169, 235620⟩,
  ⟨169, 18869000950800⟩,
  ⟨170, 1388520⟩,
  ⟨185, 120⟩,
  ⟨195, 12⟩,
  ⟨179, 132⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk5_ok : ordersOK 291 chunk5 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
