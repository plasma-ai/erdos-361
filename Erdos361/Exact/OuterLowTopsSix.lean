module

public import Erdos361.Certificates.LowBandsDense.Band6
import Erdos361.Exact.OuterLowTopsSixTop32
import Erdos361.Exact.OuterLowTopsSixTop37
import Erdos361.Exact.OuterLowTopsSixTop41
import Erdos361.Exact.OuterLowTopsSixShifted16
import Erdos361.Exact.OuterLowTopsSixShifted23
import Erdos361.Exact.OuterLowTopsSixShifted27
import Erdos361.Exact.OuterLowTopsSixShifted29
import Erdos361.Exact.OuterLowTopsSixShifted31
import Mathlib.Tactic.NormNum

/-! # Strict packing caps for the sixth band -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

private theorem six_top_cap {d b : ℕ} [NeZero d]
    (h : ∃ certs, Kernel.check d b 6 true 9 112 1000000 56000001 certs = true) :
    TopCap d b 6 (9 / 56) (1000000 / 56000001) := by
  obtain ⟨_, h⟩ := h
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_top_six {d b : ℕ} [NeZero d] (hd : 32 ≤ d)
    (hp : (d, b) ∈ band6TopPairs) : TopCap d b 6 (9 / 56) (1000000 / 56000001) := by
  simp only [band6TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try omega
  · exact six_top_cap outer_low_six_top_32_4
  · exact six_top_cap outer_low_six_top_32_8
  · exact six_top_cap outer_low_six_top_32_16
  · exact six_top_cap outer_low_six_top_33_3
  · exact six_top_cap outer_low_six_top_34_2
  · exact six_top_cap outer_low_six_top_36_12
  · exact six_top_cap outer_low_six_top_37_1
  · exact six_top_cap outer_low_six_top_38_2
  · exact six_top_cap outer_low_six_top_39_3
  · exact six_top_cap outer_low_six_top_40_20
  · exact six_top_cap outer_low_six_top_41_1
  · exact six_top_cap outer_low_six_top_43_1

private theorem six_shifted_cap {d b : ℕ} [NeZero d]
    (h : ∃ certs, Kernel.check d b 4 false 9 112 1000000 56000001 certs = true) :
    ShiftedCap d b 4 (9 / 56) (1000000 / 56000001) := by
  obtain ⟨_, h⟩ := h
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

theorem outer_low_shifted_six {d b : ℕ} [NeZero d] (hd : 16 ≤ d)
    (hp : (d, b) ∈ band6ShiftedPairs) : ShiftedCap d b 4 (9 / 56) (1000000 / 56000001) := by
  simp only [band6ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try omega
  · exact six_shifted_cap outer_low_six_shifted_16_4
  · exact six_shifted_cap outer_low_six_shifted_16_8
  · exact six_shifted_cap outer_low_six_shifted_17_1
  · exact six_shifted_cap outer_low_six_shifted_18_6
  · exact six_shifted_cap outer_low_six_shifted_19_1
  · exact six_shifted_cap outer_low_six_shifted_22_2
  · exact six_shifted_cap outer_low_six_shifted_23_1
  · exact six_shifted_cap outer_low_six_shifted_24_12
  · exact six_shifted_cap outer_low_six_shifted_25_5
  · exact six_shifted_cap outer_low_six_shifted_26_2
  · exact six_shifted_cap outer_low_six_shifted_27_3
  · exact six_shifted_cap outer_low_six_shifted_27_9
  · exact six_shifted_cap outer_low_six_shifted_29_1
  · exact six_shifted_cap outer_low_six_shifted_31_1

end Erdos361.Reciprocal
