module

public import Erdos361.Certificates.LowBandsDense.Band9
import Erdos361.Exact.OuterLowTopsNineChecks
import Erdos361.Exact.OuterLowTopsSlackSound
import Mathlib.Tactic.NormNum

/-! # Strict packing bounds at the band-nine join -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense OuterSlack

private theorem outer_low_top_nine_of_check {d b : ℕ} [NeZero d]
    {certs : List (List Branch)} (h : Kernel.check d b 9 true 3 55 1000000 110000001 certs = true) :
    TopCap d b 9 (6 / 55) (1000000 / 110000001) := by
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_top_nine {d b : ℕ} [NeZero d]
    (hd : 30 ≤ d) (hp : (d, b) ∈ band9TopPairs) :
    TopCap d b 9 (6 / 55) (1000000 / 110000001) := by
  simp only [band9TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  all_goals try omega
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check31_1 check9Top31_1)
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check32_8 check9Top32_8)
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check32_16 check9Top32_16)
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check34_2 check9Top34_2)
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check37_1 check9Top37_1)
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check38_2 check9Top38_2)
  · exact outer_low_top_nine_of_check
      (check_tighter Band9Top.check39_3 check9Top39_3)

private theorem outer_low_shifted_nine_of_check {d b : ℕ} [NeZero d]
    {certs : List (List Branch)} (h : Kernel.check d b 7 false 3 55 1000000 110000001 certs = true) :
    ShiftedCap d b 7 (6 / 55) (1000000 / 110000001) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_shifted_nine {d b : ℕ} [NeZero d]
    (_hd : 16 ≤ d) (hp : (d, b) ∈ band9ShiftedPairs) :
    ShiftedCap d b 7 (6 / 55) (1000000 / 110000001) := by
  simp only [band9ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check16_8 check9Shifted16_8)
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check19_1 check9Shifted19_1)
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check23_1 check9Shifted23_1)
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check25_5 check9Shifted25_5)
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check26_2 check9Shifted26_2)
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check27_9 check9Shifted27_9)
  · exact outer_low_shifted_nine_of_check
      (check_tighter Band9Shifted.check29_1 check9Shifted29_1)

end Erdos361.Reciprocal
