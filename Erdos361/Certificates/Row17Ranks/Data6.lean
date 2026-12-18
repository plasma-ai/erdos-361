module

public import Erdos361.Certificates.Row17Ranks.Checker

/-! # Generated Row 17 rank records from order 347 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- The consecutive odd-order records beginning at 347. -/
def chunk6 : List OrderRecord := [
  ⟨174, 104504400⟩,
  ⟨175, 212612400⟩,
  ⟨194, 12⟩,
  ⟨177, 739869890760⟩,
  ⟨179, 2520⟩,
  ⟨203, 12⟩,
  ⟨180, 140900760⟩,
  ⟨189, 180⟩,
  ⟨197, 30⟩,
  ⟨184, 23030280⟩,
  ⟨184, 18423901576080⟩,
  ⟨204, 60⟩,
  ⟨211, 12⟩,
  ⟨187, 65647501920⟩,
  ⟨194, 5460⟩,
  ⟨202, 84⟩,
  ⟨190, 54774720⟩,
  ⟨191, 2882880⟩,
  ⟨192, 2882880⟩,
  ⟨219, 30⟩,
  ⟨214, 60⟩,
  ⟨195, 214414200⟩,
  ⟨206, 264⟩,
  ⟨197, 6126120⟩,
  ⟨199, 10920⟩,
  ⟨199, 10351250380270800⟩,
  ⟨227, 60⟩,
  ⟨201, 43079927462011440⟩]

/-- Every rank count of these orders passes both cutoff tests. -/
theorem chunk6_ok : ordersOK 347 chunk6 = true := by decide +kernel

end Erdos361.Certificates.Row17Ranks
