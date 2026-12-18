module

public import Erdos361.Certificates.LowBandsDense.LevelSound
public import Erdos361.Certificates.LowBandsDense.Sound
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D9B3
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D16B4
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D16B8
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D17B1
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D18B6
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D19B1
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D22B2
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D23B1
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D24B12
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D25B5
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D26B2
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B3
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D27B9
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D29B1
import Erdos361.Certificates.LowBandsDense.Band6Shifted.D31B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D9B3
import Erdos361.Certificates.LowBandsDense.Band6Top.D16B4
import Erdos361.Certificates.LowBandsDense.Band6Top.D16B8
import Erdos361.Certificates.LowBandsDense.Band6Top.D17B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D18B6
import Erdos361.Certificates.LowBandsDense.Band6Top.D19B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D22B2
import Erdos361.Certificates.LowBandsDense.Band6Top.D23B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D24B12
import Erdos361.Certificates.LowBandsDense.Band6Top.D25B5
import Erdos361.Certificates.LowBandsDense.Band6Top.D26B2
import Erdos361.Certificates.LowBandsDense.Band6Top.D27B3
import Erdos361.Certificates.LowBandsDense.Band6Top.D27B9
import Erdos361.Certificates.LowBandsDense.Band6Top.D29B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D31B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D32B4
import Erdos361.Certificates.LowBandsDense.Band6Top.D32B8
import Erdos361.Certificates.LowBandsDense.Band6Top.D32B16
import Erdos361.Certificates.LowBandsDense.Band6Top.D33B3
import Erdos361.Certificates.LowBandsDense.Band6Top.D34B2
import Erdos361.Certificates.LowBandsDense.Band6Top.D36B12
import Erdos361.Certificates.LowBandsDense.Band6Top.D37B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D38B2
import Erdos361.Certificates.LowBandsDense.Band6Top.D39B3
import Erdos361.Certificates.LowBandsDense.Band6Top.D40B20
import Erdos361.Certificates.LowBandsDense.Band6Top.D41B1
import Erdos361.Certificates.LowBandsDense.Band6Top.D43B1
import Erdos361.Certificates.LowBandsDense.Band6Triples.D11B1
import Erdos361.Certificates.LowBandsDense.Band6Triples.D13B1
import Erdos361.Certificates.LowBandsDense.Band6TriplesTop.D11B1
import Erdos361.Certificates.LowBandsDense.Band6TriplesTop.D13B1
import Erdos361.Certificates.LowBandsDense.Band6Twelve.D12B0
import Mathlib.Tactic.NormNum

/-!
# The band-six packing caps

At the cutoff `t = 9/56` and the cap `1/56`, the top supports of arity 6 are capped at the
orders `d < 44` other than 8, 11 and 13 that do not divide `420`, and the shifted supports of
arity 4 at those orders below 32. The targets are the proper divisors `b` of `d` divisible by
`gcd(d, 420)`: `band6_pairs_iff` lists them. Each order and target is checked by subtrees
(`Tree.lean`), so its check passes with some certificates. At the order 12, which divides the
targets, the shifted supports at the target zero are capped by `13/840`. At the exceptional orders
11 and 13, the shifted supports of three labels are capped by `1/56` at the cutoff `59/364` and by
`1/52` at the cutoff `1/6`.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

/-- The orders and targets of the band-six top supports. -/
def band6TopPairs : List (ℕ × ℕ) :=
  [(9, 3), (16, 4), (16, 8), (17, 1), (18, 6), (19, 1), (22, 2), (23, 1), (24, 12), (25, 5),
    (26, 2), (27, 3), (27, 9), (29, 1), (31, 1), (32, 4), (32, 8), (32, 16), (33, 3), (34, 2),
    (36, 12), (37, 1), (38, 2), (39, 3), (40, 20), (41, 1), (43, 1)]

/-- The orders and targets of the band-six shifted supports. -/
def band6ShiftedPairs : List (ℕ × ℕ) :=
  [(9, 3), (16, 4), (16, 8), (17, 1), (18, 6), (19, 1), (22, 2), (23, 1), (24, 12), (25, 5),
    (26, 2), (27, 3), (27, 9), (29, 1), (31, 1)]

/-- The top pairs are the proper divisors divisible by `gcd(d, 420)` of the orders below 44,
other than 8, 11 and 13, that do not divide `420`; the shifted pairs are those of the orders
below 32. -/
theorem band6_pairs_iff :
    ∀ d ∈ List.range 44, ∀ b ∈ List.range 44,
      ((d, b) ∈ band6TopPairs ↔
        d ≠ 8 ∧ d ≠ 11 ∧ d ≠ 13 ∧ ¬ d ∣ 420 ∧ b ∣ d ∧ b < d ∧ Nat.gcd d 420 ∣ b) ∧
      ((d, b) ∈ band6ShiftedPairs ↔ (d, b) ∈ band6TopPairs ∧ d < 32) := by
  decide +kernel

/-- The top cap at an order and target whose check passes with some certificates. -/
theorem band6_top {d b : ℕ} [NeZero d]
    (h : ∃ certs, Kernel.check d b 6 true 9 112 1 56 certs = true) :
    TopCap d b 6 (9 / 56) (1 / 56) := by
  obtain ⟨certs, h⟩ := h
  have := topCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- The shifted cap at an order and target whose check passes with some certificates. -/
theorem band6_shifted {d b : ℕ} [NeZero d]
    (h : ∃ certs, Kernel.check d b 4 false 9 112 1 56 certs = true) :
    ShiftedCap d b 4 (9 / 56) (1 / 56) := by
  obtain ⟨certs, h⟩ := h
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) h
  norm_num at this
  exact this

/-- **Band-six top caps.** -/
theorem band6_topCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band6TopPairs) :
    TopCap d b 6 (9 / 56) (1 / 56) := by
  simp only [band6TopPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact band6_top Band6Top.check9_3
  · exact band6_top Band6Top.check16_4
  · exact band6_top Band6Top.check16_8
  · exact band6_top Band6Top.check17_1
  · exact band6_top Band6Top.check18_6
  · exact band6_top Band6Top.check19_1
  · exact band6_top Band6Top.check22_2
  · exact band6_top Band6Top.check23_1
  · exact band6_top Band6Top.check24_12
  · exact band6_top Band6Top.check25_5
  · exact band6_top Band6Top.check26_2
  · exact band6_top Band6Top.check27_3
  · exact band6_top Band6Top.check27_9
  · exact band6_top Band6Top.check29_1
  · exact band6_top Band6Top.check31_1
  · exact band6_top Band6Top.check32_4
  · exact band6_top Band6Top.check32_8
  · exact band6_top Band6Top.check32_16
  · exact band6_top Band6Top.check33_3
  · exact band6_top Band6Top.check34_2
  · exact band6_top Band6Top.check36_12
  · exact band6_top Band6Top.check37_1
  · exact band6_top Band6Top.check38_2
  · exact band6_top Band6Top.check39_3
  · exact band6_top Band6Top.check40_20
  · exact band6_top Band6Top.check41_1
  · exact band6_top Band6Top.check43_1

/-- **Band-six shifted caps.** -/
theorem band6_shiftedCap {d b : ℕ} [NeZero d] (h : (d, b) ∈ band6ShiftedPairs) :
    ShiftedCap d b 4 (9 / 56) (1 / 56) := by
  simp only [band6ShiftedPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact band6_shifted Band6Shifted.check9_3
  · exact band6_shifted Band6Shifted.check16_4
  · exact band6_shifted Band6Shifted.check16_8
  · exact band6_shifted Band6Shifted.check17_1
  · exact band6_shifted Band6Shifted.check18_6
  · exact band6_shifted Band6Shifted.check19_1
  · exact band6_shifted Band6Shifted.check22_2
  · exact band6_shifted Band6Shifted.check23_1
  · exact band6_shifted Band6Shifted.check24_12
  · exact band6_shifted Band6Shifted.check25_5
  · exact band6_shifted Band6Shifted.check26_2
  · exact band6_shifted Band6Shifted.check27_3
  · exact band6_shifted Band6Shifted.check27_9
  · exact band6_shifted Band6Shifted.check29_1
  · exact band6_shifted Band6Shifted.check31_1

/-- **Band-six order 12.** At the target zero the shifted supports of arity 4 are capped by
`13/840`. -/
theorem band6_twelveCap : ShiftedCap 12 0 4 (9 / 56) (13 / 840) := by
  have := shiftedCap_of_check (by norm_num) (by norm_num) (by norm_num) Band6Twelve.check12_0
  norm_num at this
  exact this

/-- **Band-six triples.** At the exceptional orders 11 and 13 the shifted supports of three labels
are capped by `1/56` at the cutoff `59/364` and by `1/52` at the cutoff `1/6`. -/
theorem band6_tripleCap {p : ℕ} [NeZero p] (hp : p = 11 ∨ p = 13) :
    ShiftedLevelCap p 1 4 2 (59 / 364) (1 / 56) ∧ ShiftedLevelCap p 1 4 2 (1 / 6) (1 / 52) := by
  rcases hp with rfl | rfl
  · have h1 := shiftedLevelCap_of_check (d := 11) (by norm_num) (by norm_num)
      Band6Triples.group11_1_l2
    have h2 := shiftedLevelCap_of_check (d := 11) (by norm_num) (by norm_num)
      Band6TriplesTop.group11_1_l2
    norm_num at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := shiftedLevelCap_of_check (d := 13) (by norm_num) (by norm_num)
      Band6Triples.group13_1_l2
    have h2 := shiftedLevelCap_of_check (d := 13) (by norm_num) (by norm_num)
      Band6TriplesTop.group13_1_l2
    norm_num at h1 h2
    exact ⟨h1, h2⟩

end Erdos361.Certificates.LowBandsDense
