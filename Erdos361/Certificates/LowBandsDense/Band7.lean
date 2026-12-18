module

public import Erdos361.Certificates.LowBandsDense.LevelSound
public import Erdos361.Certificates.LowBandsDense.Sound
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D16B8
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D17B1
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D18B6
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D19B1
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D22B2
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D23B1
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D25B5
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D26B2
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B3
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D27B9
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D29B1
import Erdos361.Certificates.LowBandsDense.Band7Shifted.D31B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D16B8
import Erdos361.Certificates.LowBandsDense.Band7Top.D17B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D18B6
import Erdos361.Certificates.LowBandsDense.Band7Top.D19B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D22B2
import Erdos361.Certificates.LowBandsDense.Band7Top.D23B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D25B5
import Erdos361.Certificates.LowBandsDense.Band7Top.D26B2
import Erdos361.Certificates.LowBandsDense.Band7Top.D27B3
import Erdos361.Certificates.LowBandsDense.Band7Top.D27B9
import Erdos361.Certificates.LowBandsDense.Band7Top.D29B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D31B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D32B16
import Erdos361.Certificates.LowBandsDense.Band7Top.D32B8
import Erdos361.Certificates.LowBandsDense.Band7Top.D33B3
import Erdos361.Certificates.LowBandsDense.Band7Top.D34B2
import Erdos361.Certificates.LowBandsDense.Band7Top.D36B12
import Erdos361.Certificates.LowBandsDense.Band7Top.D37B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D38B2
import Erdos361.Certificates.LowBandsDense.Band7Top.D39B3
import Erdos361.Certificates.LowBandsDense.Band7Top.D41B1
import Erdos361.Certificates.LowBandsDense.Band7Top.D43B1
import Erdos361.Certificates.LowBandsDense.Band7Triples.D13B1
import Mathlib.Tactic.NormNum

/-!
# The band-seven packing caps

At the cutoff `t = 5/36` and the cap `1/72`, the top supports of arity 7 are capped at the
orders `d < 44` other than 9, 11 and 13 that do not divide `840`, and the shifted supports of
arity 5 at those orders below 32. The targets are the proper divisors `b` of `d` divisible by
`gcd(d, 840)`: `band7_pairs_iff` lists them. At the exceptional order 13, the shifted supports of
three labels are capped by `1/78` at the top `1/7` of the band.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

/-- The orders and targets of the band-seven top supports. -/
def band7TopPairs : List (ℕ × ℕ) :=
  [(16, 8), (17, 1), (18, 6), (19, 1), (22, 2), (23, 1), (25, 5), (26, 2), (27, 3), (27, 9),
    (29, 1), (31, 1), (32, 8), (32, 16), (33, 3), (34, 2), (36, 12), (37, 1), (38, 2), (39, 3),
    (41, 1), (43, 1)]

/-- The orders and targets of the band-seven shifted supports. -/
def band7ShiftedPairs : List (ℕ × ℕ) :=
  [(16, 8), (17, 1), (18, 6), (19, 1), (22, 2), (23, 1), (25, 5), (26, 2), (27, 3), (27, 9),
    (29, 1), (31, 1)]

/-- The top pairs are the proper divisors divisible by `gcd(d, 840)` of the orders below 44,
other than 9, 11 and 13, that do not divide `840`; the shifted pairs are those of the orders
below 32. -/
theorem band7_pairs_iff :
    ∀ d ∈ List.range 44, ∀ b ∈ List.range 44,
      ((d, b) ∈ band7TopPairs ↔
        d ≠ 9 ∧ d ≠ 11 ∧ d ≠ 13 ∧ ¬ d ∣ 840 ∧ b ∣ d ∧ b < d ∧ Nat.gcd d 840 ∣ b) ∧
      ((d, b) ∈ band7ShiftedPairs ↔ (d, b) ∈ band7TopPairs ∧ d < 32) := by
  decide +kernel

/-- The top cap at a checked order and target. -/
theorem band7_top {d b : ℕ} [NeZero d] {certs : List (List Branch)}
    (h : Kernel.check d b 7 true 5 72 1 72 certs = true) : TopCap d b 7 (5 / 36) (1 / 72) := by
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- The shifted cap at a checked order and target. -/
theorem band7_shifted {d b : ℕ} [NeZero d] {certs : List (List Branch)}
    (h : Kernel.check d b 5 false 5 72 1 72 certs = true) :
    ShiftedCap d b 5 (5 / 36) (1 / 72) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- **Band-seven top caps.** -/
theorem band7_topCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band7TopPairs) :
    TopCap d b 7 (5 / 36) (1 / 72) := by
  simp only [band7TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact band7_top Band7Top.check16_8
  · exact band7_top Band7Top.check17_1
  · exact band7_top Band7Top.check18_6
  · exact band7_top Band7Top.check19_1
  · exact band7_top Band7Top.check22_2
  · exact band7_top Band7Top.check23_1
  · exact band7_top Band7Top.check25_5
  · exact band7_top Band7Top.check26_2
  · exact band7_top Band7Top.check27_3
  · exact band7_top Band7Top.check27_9
  · exact band7_top Band7Top.check29_1
  · exact band7_top Band7Top.check31_1
  · exact band7_top Band7Top.check32_8
  · exact band7_top Band7Top.check32_16
  · exact band7_top Band7Top.check33_3
  · exact band7_top Band7Top.check34_2
  · exact band7_top Band7Top.check36_12
  · exact band7_top Band7Top.check37_1
  · exact band7_top Band7Top.check38_2
  · exact band7_top Band7Top.check39_3
  · exact band7_top Band7Top.check41_1
  · exact band7_top Band7Top.check43_1

/-- **Band-seven shifted caps.** -/
theorem band7_shiftedCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band7ShiftedPairs) :
    ShiftedCap d b 5 (5 / 36) (1 / 72) := by
  simp only [band7ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact band7_shifted Band7Shifted.check16_8
  · exact band7_shifted Band7Shifted.check17_1
  · exact band7_shifted Band7Shifted.check18_6
  · exact band7_shifted Band7Shifted.check19_1
  · exact band7_shifted Band7Shifted.check22_2
  · exact band7_shifted Band7Shifted.check23_1
  · exact band7_shifted Band7Shifted.check25_5
  · exact band7_shifted Band7Shifted.check26_2
  · exact band7_shifted Band7Shifted.check27_3
  · exact band7_shifted Band7Shifted.check27_9
  · exact band7_shifted Band7Shifted.check29_1
  · exact band7_shifted Band7Shifted.check31_1

/-- **Band-seven three-label cap.** At the exceptional order 13 and its target 1, the shifted
supports of three labels are capped by `1/78` at the cutoff `1/7`. -/
theorem band7_tripleCap : ShiftedLevelCap 13 1 5 2 (1 / 7) (1 / 78) := by
  have := shiftedLevelCap_of_check (d := 13) (by norm_num) (by norm_num) Band7Triples.group13_1_l2
  norm_num at this
  exact this

end Erdos361.Certificates.LowBandsDense
