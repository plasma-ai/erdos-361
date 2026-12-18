module

public import Erdos361.Certificates.LowBandsDense.LevelSound
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D16B8
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D19B1
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D23B1
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D25B5
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D26B2
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D27B9
import Erdos361.Certificates.LowBandsDense.Band9Shifted.D29B1
import Erdos361.Certificates.LowBandsDense.Band9Top.D16B8
import Erdos361.Certificates.LowBandsDense.Band9Top.D19B1
import Erdos361.Certificates.LowBandsDense.Band9Top.D23B1
import Erdos361.Certificates.LowBandsDense.Band9Top.D25B5
import Erdos361.Certificates.LowBandsDense.Band9Top.D26B2
import Erdos361.Certificates.LowBandsDense.Band9Top.D27B9
import Erdos361.Certificates.LowBandsDense.Band9Top.D29B1
import Erdos361.Certificates.LowBandsDense.Band9Top.D31B1
import Erdos361.Certificates.LowBandsDense.Band9Top.D32B16
import Erdos361.Certificates.LowBandsDense.Band9Top.D32B8
import Erdos361.Certificates.LowBandsDense.Band9Top.D34B2
import Erdos361.Certificates.LowBandsDense.Band9Top.D37B1
import Erdos361.Certificates.LowBandsDense.Band9Top.D38B2
import Erdos361.Certificates.LowBandsDense.Band9Top.D39B3
import Erdos361.Certificates.LowBandsDense.Band9Triples.D17B1
import Mathlib.Tactic.NormNum

/-!
# The band-nine packing caps

At the cutoff `t = 6/55` and the cap `1/110`, the top supports of arity 9 are capped at the
orders `d < 40` other than 13 and 17 that do not divide `27720`, and the shifted supports of
arity 7 at those orders below 30. The targets are the proper divisors `b` of `d` divisible by
`gcd(d, 27720)`: `band9_pairs_iff` lists them.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

/-- The orders and targets of the band-nine top supports. -/
def band9TopPairs : List (ℕ × ℕ) :=
  [(16, 8), (19, 1), (23, 1), (25, 5), (26, 2), (27, 9), (29, 1), (31, 1), (32, 8), (32, 16),
    (34, 2), (37, 1), (38, 2), (39, 3)]

/-- The orders and targets of the band-nine shifted supports. -/
def band9ShiftedPairs : List (ℕ × ℕ) :=
  [(16, 8), (19, 1), (23, 1), (25, 5), (26, 2), (27, 9), (29, 1)]

/-- The top pairs are the proper divisors divisible by `gcd(d, 27720)` of the orders below 40,
other than 13 and 17, that do not divide `27720`; the shifted pairs are those of the orders below
30. -/
theorem band9_pairs_iff :
    ∀ d ∈ List.range 40, ∀ b ∈ List.range 40,
      ((d, b) ∈ band9TopPairs ↔
        d ≠ 13 ∧ d ≠ 17 ∧ ¬ d ∣ 27720 ∧ b ∣ d ∧ b < d ∧ Nat.gcd d 27720 ∣ b) ∧
      ((d, b) ∈ band9ShiftedPairs ↔ (d, b) ∈ band9TopPairs ∧ d < 30) := by
  decide +kernel

/-- The top cap at a checked order and target. -/
theorem band9_top {d b : ℕ} [NeZero d] {certs : List (List Branch)}
    (h : Kernel.check d b 9 true 3 55 1 110 certs = true) : TopCap d b 9 (6 / 55) (1 / 110) := by
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- The shifted cap at a checked order and target. -/
theorem band9_shifted {d b : ℕ} [NeZero d] {certs : List (List Branch)}
    (h : Kernel.check d b 7 false 3 55 1 110 certs = true) :
    ShiftedCap d b 7 (6 / 55) (1 / 110) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- **Band-nine top caps.** -/
theorem band9_topCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band9TopPairs) :
    TopCap d b 9 (6 / 55) (1 / 110) := by
  simp only [band9TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact band9_top Band9Top.check16_8
  · exact band9_top Band9Top.check19_1
  · exact band9_top Band9Top.check23_1
  · exact band9_top Band9Top.check25_5
  · exact band9_top Band9Top.check26_2
  · exact band9_top Band9Top.check27_9
  · exact band9_top Band9Top.check29_1
  · exact band9_top Band9Top.check31_1
  · exact band9_top Band9Top.check32_8
  · exact band9_top Band9Top.check32_16
  · exact band9_top Band9Top.check34_2
  · exact band9_top Band9Top.check37_1
  · exact band9_top Band9Top.check38_2
  · exact band9_top Band9Top.check39_3

/-- **Band-nine shifted caps.** -/
theorem band9_shiftedCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band9ShiftedPairs) :
    ShiftedCap d b 7 (6 / 55) (1 / 110) := by
  simp only [band9ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact band9_shifted Band9Shifted.check16_8
  · exact band9_shifted Band9Shifted.check19_1
  · exact band9_shifted Band9Shifted.check23_1
  · exact band9_shifted Band9Shifted.check25_5
  · exact band9_shifted Band9Shifted.check26_2
  · exact band9_shifted Band9Shifted.check27_9
  · exact band9_shifted Band9Shifted.check29_1

/-- **Band-nine three-label cap.** At the exceptional order 17 and its target 1, the shifted
supports of three labels are capped by `1/136` at the cutoff `1/9`. -/
theorem band9_tripleCap : ShiftedLevelCap 17 1 7 2 (1 / 9) (1 / 136) := by
  have := shiftedLevelCap_of_check (d := 17) (by norm_num) (by norm_num) Band9Triples.group17_1_l2
  norm_num at this
  exact this

end Erdos361.Certificates.LowBandsDense
