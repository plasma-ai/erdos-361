module

public import Erdos361.Certificates.T4Exclusion.Checker
public import Erdos361.Certificates.T4Exclusion.Search
import Erdos361.Certificates.T4Exclusion.Order24
import Erdos361.Certificates.T4Exclusion.Order32
import Erdos361.Certificates.T4Exclusion.Order36
import Erdos361.Certificates.T4Exclusion.Order40

/-! # Literal exclusions of half-word pairs

Order 24 uses the level checks; orders 32, 36 and 40 use the pruned search, which also uses
the size of the half-word sum. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Exclusion

/-- **Order 24, rank 7.** Every pair `0 ∈ U ⊆ V` in `ZMod 24` with `|U| + |V| = 7` has `12`
in `X + X` for its half-word sum `X = (U + U) + (V + V)`. -/
theorem order24_hits {U V : Finset (ZMod 24)} (h0 : 0 ∈ U) (hUV : U ⊆ V)
    (hk : U.card + V.card = 7) : (12 : ZMod 24) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) := by
  have c2 := covered_succ (covered_one (e := 24) 12) le_rfl step24_1
  have c3 := covered_succ c2 (by omega) step24_2
  have c4 := covered_succ c3 (by omega) step24_3
  have c5 := covered_succ c4 (by omega) step24_4
  have c6 := covered_succ c5 (by omega) step24_5
  have hle := Finset.card_le_card hUV
  have hU := Finset.card_pos.mpr ⟨0, h0⟩
  have h := (by omega : (V.card = 4 ∧ U.card = 2 + 1) ∨ (V.card = 5 ∧ U.card = 1 + 1) ∨
    (V.card = 6 ∧ U.card = 0 + 1))
  rcases h with ⟨hV, hU⟩ | ⟨hV, hU⟩ | ⟨hV, hU⟩
  · simpa using hits_of_levels c4 final24_4 h0 hUV hV hU
  · simpa using hits_of_levels c5 final24_5 h0 hUV hV hU
  · simpa using hits_of_levels c6 final24_6 h0 hUV hV hU

/-- **Order 32, rank 9.** Every pair `0 ∈ U ⊆ V` in `ZMod 32` with `|U| + |V| = 9` whose
half-word sum `X` has `15 ≤ |X|` and `2 |X| + 2 ≤ 32` has every nonzero multiple of 4 in
`X + X`. -/
theorem order32_hits {t : ℕ} (ht : t ∈ ({4, 8, 12, 16, 20, 24, 28} : Finset ℕ))
    {U V : Finset (ZMod 32)} (h0 : 0 ∈ U) (hUV : U ⊆ V) (hk : U.card + V.card = 9)
    (hlo : 15 ≤ ((U + U) + (V + V)).card) (hup : 2 * ((U + U) + (V + V)).card + 2 ≤ 32) :
    (t : ZMod 32) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hits_of_search search32_4 h0 hUV hk hlo hup, hits_of_search search32_8 h0 hUV hk hlo hup,
    hits_of_search search32_12 h0 hUV hk hlo hup, hits_of_search search32_16 h0 hUV hk hlo hup,
    hits_of_search search32_20 h0 hUV hk hlo hup, hits_of_search search32_24 h0 hUV hk hlo hup,
    hits_of_search search32_28 h0 hUV hk hlo hup]

/-- **Order 36, rank 10.** Every pair `0 ∈ U ⊆ V` in `ZMod 36` with `|U| + |V| = 10` whose
half-word sum `X` has `17 ≤ |X|` and `2 |X| + 2 ≤ 36` has `12` and `24` in `X + X`. -/
theorem order36_hits {t : ℕ} (ht : t ∈ ({12, 24} : Finset ℕ))
    {U V : Finset (ZMod 36)} (h0 : 0 ∈ U) (hUV : U ⊆ V) (hk : U.card + V.card = 10)
    (hlo : 17 ≤ ((U + U) + (V + V)).card) (hup : 2 * ((U + U) + (V + V)).card + 2 ≤ 36) :
    (t : ZMod 36) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  exacts [hits_of_search search36_12 h0 hUV hk hlo hup, hits_of_search search36_24 h0 hUV hk hlo hup]

/-- **Order 40, rank 11.** Every pair `0 ∈ U ⊆ V` in `ZMod 40` with `|U| + |V| = 11` whose
half-word sum `X` has `19 ≤ |X|` and `2 |X| + 2 ≤ 40` has `20` in `X + X`. -/
theorem order40_hits {U V : Finset (ZMod 40)} (h0 : 0 ∈ U) (hUV : U ⊆ V)
    (hk : U.card + V.card = 11) (hlo : 19 ≤ ((U + U) + (V + V)).card)
    (hup : 2 * ((U + U) + (V + V)).card + 2 ≤ 40) :
    ((20 : ℕ) : ZMod 40) ∈ ((U + U) + (V + V)) + ((U + U) + (V + V)) :=
  hits_of_search search40_20 h0 hUV hk hlo hup

end Erdos361.Certificates.T4Exclusion
