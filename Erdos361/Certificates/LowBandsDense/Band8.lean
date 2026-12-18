module

public import Erdos361.Certificates.LowBandsDense.Sound
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D16B8
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D17B1
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D19B1
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D22B2
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D23B1
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D25B5
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D26B2
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D27B9
import Erdos361.Certificates.LowBandsDense.Band8Shifted.D29B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D16B8
import Erdos361.Certificates.LowBandsDense.Band8Top.D17B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D19B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D22B2
import Erdos361.Certificates.LowBandsDense.Band8Top.D23B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D25B5
import Erdos361.Certificates.LowBandsDense.Band8Top.D26B2
import Erdos361.Certificates.LowBandsDense.Band8Top.D27B9
import Erdos361.Certificates.LowBandsDense.Band8Top.D29B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D31B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D32B16
import Erdos361.Certificates.LowBandsDense.Band8Top.D32B8
import Erdos361.Certificates.LowBandsDense.Band8Top.D33B3
import Erdos361.Certificates.LowBandsDense.Band8Top.D34B2
import Erdos361.Certificates.LowBandsDense.Band8Top.D37B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D38B2
import Erdos361.Certificates.LowBandsDense.Band8Top.D39B3
import Erdos361.Certificates.LowBandsDense.Band8Top.D41B1
import Erdos361.Certificates.LowBandsDense.Band8Top.D43B1
import Mathlib.Tactic.NormNum

/-!
# The band-eight packing caps

At the cutoff `t = 11/90` and the cap `1/90`, the top supports of arity 8 are capped at the
orders `d < 44` other than 11 and 13 that do not divide `2520`, and the shifted supports of
arity 6 at those orders below 30. The targets are the proper divisors `b` of `d` divisible by
`gcd(d, 2520)`: `band8_pairs_iff` lists them.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

/-- The orders and targets of the band-eight top supports. -/
def band8TopPairs : List (ℕ × ℕ) :=
  [(16, 8), (17, 1), (19, 1), (22, 2), (23, 1), (25, 5), (26, 2), (27, 9), (29, 1), (31, 1),
    (32, 8), (32, 16), (33, 3), (34, 2), (37, 1), (38, 2), (39, 3), (41, 1), (43, 1)]

/-- The orders and targets of the band-eight shifted supports. -/
def band8ShiftedPairs : List (ℕ × ℕ) :=
  [(16, 8), (17, 1), (19, 1), (22, 2), (23, 1), (25, 5), (26, 2), (27, 9), (29, 1)]

/-- The top pairs are the proper divisors divisible by `gcd(d, 2520)` of the orders below 44,
other than 11 and 13, that do not divide `2520`; the shifted pairs are those of the orders below
30. -/
theorem band8_pairs_iff :
    ∀ d ∈ List.range 44, ∀ b ∈ List.range 44,
      ((d, b) ∈ band8TopPairs ↔
        d ≠ 11 ∧ d ≠ 13 ∧ ¬ d ∣ 2520 ∧ b ∣ d ∧ b < d ∧ Nat.gcd d 2520 ∣ b) ∧
      ((d, b) ∈ band8ShiftedPairs ↔ (d, b) ∈ band8TopPairs ∧ d < 30) := by
  decide +kernel

/-- The top cap at a checked order and target. -/
theorem band8_top {d b : ℕ} [NeZero d] {certs : List (List Branch)}
    (h : Kernel.check d b 8 true 11 180 1 90 certs = true) : TopCap d b 8 (11 / 90) (1 / 90) := by
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- The shifted cap at a checked order and target. -/
theorem band8_shifted {d b : ℕ} [NeZero d] {certs : List (List Branch)}
    (h : Kernel.check d b 6 false 11 180 1 90 certs = true) :
    ShiftedCap d b 6 (11 / 90) (1 / 90) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- **Band-eight top caps.** -/
theorem band8_topCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band8TopPairs) :
    TopCap d b 8 (11 / 90) (1 / 90) := by
  simp only [band8TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact band8_top Band8Top.check16_8
  · exact band8_top Band8Top.check17_1
  · exact band8_top Band8Top.check19_1
  · exact band8_top Band8Top.check22_2
  · exact band8_top Band8Top.check23_1
  · exact band8_top Band8Top.check25_5
  · exact band8_top Band8Top.check26_2
  · exact band8_top Band8Top.check27_9
  · exact band8_top Band8Top.check29_1
  · exact band8_top Band8Top.check31_1
  · exact band8_top Band8Top.check32_8
  · exact band8_top Band8Top.check32_16
  · exact band8_top Band8Top.check33_3
  · exact band8_top Band8Top.check34_2
  · exact band8_top Band8Top.check37_1
  · exact band8_top Band8Top.check38_2
  · exact band8_top Band8Top.check39_3
  · exact band8_top Band8Top.check41_1
  · exact band8_top Band8Top.check43_1

/-- **Band-eight shifted caps.** -/
theorem band8_shiftedCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band8ShiftedPairs) :
    ShiftedCap d b 6 (11 / 90) (1 / 90) := by
  simp only [band8ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact band8_shifted Band8Shifted.check16_8
  · exact band8_shifted Band8Shifted.check17_1
  · exact band8_shifted Band8Shifted.check19_1
  · exact band8_shifted Band8Shifted.check22_2
  · exact band8_shifted Band8Shifted.check23_1
  · exact band8_shifted Band8Shifted.check25_5
  · exact band8_shifted Band8Shifted.check26_2
  · exact band8_shifted Band8Shifted.check27_9
  · exact band8_shifted Band8Shifted.check29_1

end Erdos361.Certificates.LowBandsDense
