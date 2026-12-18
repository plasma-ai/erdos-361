module

public import Erdos361.Certificates.LowBandsDense.Band8
import Erdos361.Exact.OuterLowTopsEightChecks
import Erdos361.Exact.OuterLowTopsSlackSound
import Mathlib.Tactic.NormNum

/-! # Strict packing bounds at the band-eight join -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense OuterSlack

private theorem outer_low_top_eight_of_check {d b : ℕ} [NeZero d]
    {certs : List (List Branch)} (h : Kernel.check d b 8 true 11 180 1000000 90000001 certs = true) :
    TopCap d b 8 (11 / 90) (1000000 / 90000001) := by
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_top_eight {d b : ℕ} [NeZero d]
    (hd : 30 ≤ d) (hp : (d, b) ∈ band8TopPairs) (hne : d ≠ 33) :
    TopCap d b 8 (11 / 90) (1000000 / 90000001) := by
  simp only [band8TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try omega
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check31_1 check8Top31_1)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check32_8 check8Top32_8)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check32_16 check8Top32_16)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check34_2 check8Top34_2)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check37_1 check8Top37_1)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check38_2 check8Top38_2)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check39_3 check8Top39_3)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check41_1 check8Top41_1)
  · exact outer_low_top_eight_of_check
      (check_tighter Band8Top.check43_1 check8Top43_1)

private theorem outer_low_shifted_eight_of_check {d b : ℕ} [NeZero d]
    {certs : List (List Branch)} (h : Kernel.check d b 6 false 11 180 1000000 90000001 certs = true) :
    ShiftedCap d b 6 (11 / 90) (1000000 / 90000001) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_shifted_eight {d b : ℕ} [NeZero d]
    (_hd : 16 ≤ d) (hp : (d, b) ∈ band8ShiftedPairs) (hne : d ≠ 22) :
    ShiftedCap d b 6 (11 / 90) (1000000 / 90000001) := by
  simp only [band8ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check16_8 check8Shifted16_8)
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check17_1 check8Shifted17_1)
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check19_1 check8Shifted19_1)
  · exact absurd rfl hne
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check23_1 check8Shifted23_1)
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check25_5 check8Shifted25_5)
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check26_2 check8Shifted26_2)
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check27_9 check8Shifted27_9)
  · exact outer_low_shifted_eight_of_check
      (check_tighter Band8Shifted.check29_1 check8Shifted29_1)

end Erdos361.Reciprocal
