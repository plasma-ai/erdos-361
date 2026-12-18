module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Row0SevenRank.Orders
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Sevenfold rank exceptions of row 0

In the actual stabilizer quotient of order `c` of seven short slots, the occupied labels `A ∋ 0`
satisfy Kneser's bound `7 |A| ≤ c + 5`, and the sevenfold `7 A` omits the target, the residue of a
multiple of `60060`. Then `|A| / c ≤ 3/17`, except at order `16` with three labels, the target `8`
and an odd label. Only the orders `9` and `16` require enumeration. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0SevenRank

/-- Order `16`, for every label `p`. -/
theorem order16_hits (p q : ZMod 16) : ({0, p, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, p, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, p, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, p, q} : Finset (ZMod 16)) ∨ p.val % 2 = 1 ∨
        q.val % 2 = 1) := by
  fin_cases p
  exacts [order16_hits_0 q, order16_hits_1 q, order16_hits_2 q, order16_hits_3 q,
    order16_hits_4 q, order16_hits_5 q, order16_hits_6 q, order16_hits_7 q, order16_hits_8 q,
    order16_hits_9 q, order16_hits_10 q, order16_hits_11 q, order16_hits_12 q,
    order16_hits_13 q, order16_hits_14 q, order16_hits_15 q]

/-- Every multiple of a set containing zero contains zero. -/
private theorem zero_mem_nsmul {G : Type} [AddCommGroup G] [DecidableEq G] {C : Finset G}
    (hC : (0 : G) ∈ C) (k : ℕ) : (0 : G) ∈ k • C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨0, ih, 0, hC, zero_add 0⟩

/-- A set of two labels containing zero is `{0, p}`. -/
private theorem eq_pair_zero {G : Type} [DecidableEq G] [Zero G] {A : Finset G} (h0 : 0 ∈ A)
    (hA : A.card = 2) : ∃ p, A = {0, p} := by
  obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp hA
  rcases Finset.mem_insert.mp h0 with h | h
  · exact ⟨y, by rw [← h]⟩
  · exact ⟨x, by rw [Finset.mem_singleton.mp h, Finset.pair_comm]⟩

/-- A set of three labels containing zero is `{0, p, q}`. -/
private theorem eq_triple_zero {G : Type} [DecidableEq G] [Zero G] {A : Finset G} (h0 : 0 ∈ A)
    (hA : A.card = 3) : ∃ p q, A = {0, p, q} := by
  obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.mp hA
  rcases Finset.mem_insert.mp h0 with h | h
  · exact ⟨y, z, by rw [← h]⟩
  rcases Finset.mem_insert.mp h with h | h
  · exact ⟨x, z, by rw [← h, Finset.insert_comm]⟩
  · refine ⟨x, y, ?_⟩
    rw [Finset.mem_singleton.mp h]
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- The residues of the multiples of `60060` modulo `9`. -/
private theorem targets9 : ∀ r : ZMod 9, 60060 * r = 0 ∨ 60060 * r = 3 ∨ 60060 * r = 6 := by
  decide +kernel

/-- The residues of the multiples of `60060` modulo `16`. -/
private theorem targets16 :
    ∀ r : ZMod 16, 60060 * r = 0 ∨ 60060 * r = 4 ∨ 60060 * r = 8 ∨ 60060 * r = 12 := by
  decide +kernel

/-- **Sevenfold rank exceptions**. At an order `c` not
dividing `60060`, labels `A ∋ 0` with `7 |A| ≤ c + 5` whose sevenfold omits the residue of a
multiple of `60060` and whose density exceeds `3/17` occur only at order `16`, with three labels,
the target `8` and an odd label. -/
theorem sevenRank_exception {c : ℕ} [NeZero c] (hdvd : ¬ c ∣ 60060) {A : Finset (ZMod c)}
    (h0 : (0 : ZMod c) ∈ A) (hrank : 7 * A.card ≤ c + 5) {m : ℕ}
    (hmiss : ((60060 * m : ℕ) : ZMod c) ∉ 7 • A) (h17 : 3 * c < 17 * A.card) :
    c = 16 ∧ A.card = 3 ∧ ((60060 * m : ℕ) : ZMod c) = 8 ∧ ∃ u ∈ A, ZMod.val u % 2 = 1 := by
  have hc : c < 22 := by omega
  have hz := zero_mem_nsmul h0 7
  push_cast at hmiss ⊢
  interval_cases c <;> norm_num at hdvd <;> try omega
  · obtain ⟨p, rfl⟩ := eq_pair_zero h0 (by omega)
    have hk : ({0, p} : Finset (ZMod 9)).card = 2 := by omega
    obtain ⟨h3, h6⟩ := order9_hits p hk
    rcases targets9 (m : ZMod 9) with h | h | h <;> rw [h] at hmiss
    · exact absurd hz hmiss
    · exact absurd h3 hmiss
    · exact absurd h6 hmiss
  · have hk : A.card = 3 := by omega
    obtain ⟨p, q, rfl⟩ := eq_triple_zero h0 hk
    obtain ⟨h4, h12, h8⟩ := order16_hits p q hk
    rcases targets16 (m : ZMod 16) with h | h | h | h <;> rw [h] at hmiss ⊢
    · exact absurd hz hmiss
    · exact absurd h4 hmiss
    · refine ⟨rfl, hk, rfl, ?_⟩
      rcases h8 with h8 | h8 | h8
      · exact absurd h8 hmiss
      · exact ⟨p, by simp, h8⟩
      · exact ⟨q, by simp, h8⟩
    · exact absurd h12 hmiss

end Erdos361.Certificates.Row0SevenRank
