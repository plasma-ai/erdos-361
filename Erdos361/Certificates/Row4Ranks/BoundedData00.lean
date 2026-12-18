module

public import Erdos361.Certificates.Row4Ranks.Bounded
public import Erdos361.Certificates.Row4Ranks.Classes

@[expose] public section

namespace Erdos361.Certificates.Row4Ranks

/-- Bounded-order rank witnesses, shard 00. -/
def indices00 : List Row6PairCap.Index := [
  ⟨17, 9, [9, 5, 3, 3, 2, 2, 2, 2]⟩,
  ⟨19, 10, [10, 5, 4, 3, 2, 2, 2, 2, 2]⟩,
  ⟨23, 12, [12, 6, 4, 3, 3, 2, 2, 2, 2, 2, 2]⟩,
  ⟨25, 13, [13, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2]⟩,
  ⟨27, 14, [0, 0, 5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨29, 15, [15, 8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨31, 16, [16, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨37, 19, [19, 10, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨39, 20, [0, 0, 7, 6, 6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨41, 21, [21, 11, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨43, 22, [22, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨45, 24, [0, 0, 0, 0, 5, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩,
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem indices00_ok :
    indices00.all (fun i => rankClasses.all (fun p => indexOK p.1 p.2 i)) = true := by
  decide +kernel

end Erdos361.Certificates.Row4Ranks
