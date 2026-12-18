module

public import Erdos361.Certificates.LowBandsDense.Band7
import Erdos361.Exact.OuterLowTopsSevenChecks
import Erdos361.Exact.OuterLowTopsSlackSound
import Mathlib.Tactic.NormNum

/-! # Strict packing bounds at the band-seven join -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense OuterSlack

private theorem outer_low_top_seven_of_check {d b : ℕ} [NeZero d]
    {certs : List (List Branch)} (h : Kernel.check d b 7 true 5 72 1000000 72000001 certs = true) :
    TopCap d b 7 (5 / 36) (1000000 / 72000001) := by
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_top_seven {d b : ℕ} [NeZero d]
    (hd : 32 ≤ d) (hp : (d, b) ∈ band7TopPairs) :
    TopCap d b 7 (5 / 36) (1000000 / 72000001) := by
  simp only [band7TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try omega
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check32_8 check7Top32_8)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check32_16 check7Top32_16)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check33_3 check7Top33_3)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check34_2 check7Top34_2)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check36_12 check7Top36_12)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check37_1 check7Top37_1)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check38_2 check7Top38_2)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check39_3 check7Top39_3)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check41_1 check7Top41_1)
  · exact outer_low_top_seven_of_check
      (check_tighter Band7Top.check43_1 check7Top43_1)

private theorem outer_low_shifted_seven_of_check {d b : ℕ} [NeZero d]
    {certs : List (List Branch)} (h : Kernel.check d b 5 false 5 72 1000000 72000001 certs = true) :
    ShiftedCap d b 5 (5 / 36) (1000000 / 72000001) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_shifted_seven {d b : ℕ} [NeZero d]
    (_hd : 16 ≤ d) (hp : (d, b) ∈ band7ShiftedPairs) :
    ShiftedCap d b 5 (5 / 36) (1000000 / 72000001) := by
  simp only [band7ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check16_8 check7Shifted16_8)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check17_1 check7Shifted17_1)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check18_6 check7Shifted18_6)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check19_1 check7Shifted19_1)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check22_2 check7Shifted22_2)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check23_1 check7Shifted23_1)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check25_5 check7Shifted25_5)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check26_2 check7Shifted26_2)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check27_3 check7Shifted27_3)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check27_9 check7Shifted27_9)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check29_1 check7Shifted29_1)
  · exact outer_low_shifted_seven_of_check
      (check_tighter Band7Shifted.check31_1 check7Shifted31_1)

end Erdos361.Reciprocal
