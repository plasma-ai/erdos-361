module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 459 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 459. -/
def chunk8 : List OrderRecord := [
  ⟨254, 120⟩,
  ⟨231, 16699803120⟩,
  ⟨232, 16699803120⟩,
  ⟨239, 240⟩,
  ⟨234, 33975461520⟩,
  ⟨267, 12⟩,
  ⟨236, 15528240⟩,
  ⟨257, 210⟩,
  ⟨249, 180⟩,
  ⟨264, 60⟩,
  ⟨240, 41081040⟩,
  ⟨258, 252⟩,
  ⟨275, 12⟩,
  ⟨244, 38984400⟩,
  ⟨244, 14529155175334800⟩,
  ⟨245, 173887560⟩,
  ⟨246, 34026124532400⟩,
  ⟨260, 840⟩,
  ⟨274, 60⟩,
  ⟨283, 12⟩,
  ⟨250, 14090076000⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk8_ok : ordersOK 459 chunk8 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
