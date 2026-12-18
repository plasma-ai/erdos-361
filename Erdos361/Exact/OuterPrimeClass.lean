module

public import Erdos361.Exact.OuterPrimeNear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forcing label one from a competitive prefix -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a W : ℕ} {C T : Finset ℕ} {v : ZMod p}

/-- Any prescribed class can be reached with at most p - 1 copies
of a nonzero class. -/
private theorem reach (hp : p.Prime) (hv : v ≠ 0) (u : ZMod p) :
    ∃ j : ℕ, j < p ∧ (j : ZMod p) * v = u := by
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨(u / v).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hv]⟩

private theorem take_terms (hT : ∀ x ∈ T, (x : ZMod p) = v ∧ x ≤ m + width p)
    {j : ℕ} (hj : j ≤ T.card) :
    ∃ B ⊆ T, ((∑ x ∈ B, x : ℕ) : ZMod p) = j * v ∧ (∑ x ∈ B, x) ≤ j * (m + width p) := by
  obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq hj
  refine ⟨B, hB, ?_, ?_⟩
  · rw [Nat.cast_sum, Finset.sum_congr (rfl : B = B) (fun x hx => (hT x (hB hx)).1),
      Finset.sum_const, hc, nsmul_eq_mul]
  · simpa only [smul_eq_mul, hc] using Finset.sum_le_card_nsmul B (fun x => x) (m + width p)
      (fun x hx => (hT x (hB hx)).2)

/-- W is a completable deficit. The additional slack covers rounding
and the cost of selecting distinct representatives. -/
structure Margin (p N m W : ℕ) : Prop where
  room : m + width p ≤ N
  floor : p ≤ W
  small : p * (p * width p + W) ≤ m
  top : N + 2 * (p * width p + W) < 2 * m

variable (D : Data p n N t m a) (H : Margin p N m W)
  (havoid : ∀ B ⊆ C, ((∑ b ∈ B, b : ℕ) : ZMod p) = n → n < (∑ b ∈ B, b) + W)

include D H havoid

private theorem label (hv : v ≠ 0) (hs : T ⊆ C) (hc : p ≤ T.card)
    (hT : ∀ x ∈ T, (x : ZMod p) = v ∧ x ≤ m + width p) :
    (2 * t : ℕ) * v = (n : ZMod p) := by
  obtain ⟨j, hj, he⟩ := reach D.prime hv n
  obtain ⟨B, hB, hb, hsum⟩ := take_terms hT (hj.le.trans hc)
  have h := havoid B (hB.trans hs) (hb.trans he)
  have hp := D.odd
  have hsl : p * width p + W ≤ m :=
    (Nat.le_mul_of_pos_left _ D.prime.pos).trans H.small
  have hj' : j = 2 * t := by
    by_contra hne
    have h1 := Nat.mul_le_mul_right m (show j + 1 ≤ 2 * t by omega)
    have h2 := Nat.mul_le_mul_right (width p) hj.le
    nlinarith only [D.target, h1, h2, hsl, h, hsum, Nat.zero_le (t * a)]
  rwa [hj'] at he

private theorem force (hv : v ≠ 0) (hs : T ⊆ C) (hc : p ≤ T.card)
    (hT : ∀ x ∈ T, (x : ZMod p) = v ∧ x ≤ m + width p)
    {x : ℕ} (hx : x ∈ C) (hxN : x ≤ N) (hnd : ¬ p ∣ x) :
    p ∣ x + n ∧ N < 2 * x ∧ n ≤ 2 * t * x + N := by
  have hlabel := label D H havoid hv hs hc hT
  obtain ⟨j, hj, he⟩ := reach D.prime hv ((n : ZMod p) - x)
  have hpos := D.large
  have hp := D.odd
  have hj' : j < 2 * t := by
    by_contra! h
    rw [show j = 2 * t by omega, hlabel] at he
    exact hnd ((ZMod.natCast_eq_zero_iff _ _).mp (sub_eq_self.mp he.symm))
  have hc' : j ≤ (T.erase x).card := by
    have := Finset.pred_card_le_card_erase (s := T) (a := x)
    omega
  obtain ⟨B, hB, hb, hsum⟩ := take_terms (T := T.erase x)
    (fun y hy => hT y (Finset.mem_erase.mp hy).2) hc'
  have hnot : x ∉ B := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
  have h := havoid (insert x B) (Finset.insert_subset hx
    (hB.trans ((Finset.erase_subset _ _).trans hs))) (by
      rw [Finset.sum_insert hnot, Nat.cast_add, hb, he, add_sub_cancel])
  rw [Finset.sum_insert hnot] at h
  have htop := H.top
  have hw := Nat.mul_le_mul_right (width p) hj.le
  have hbnd : 2 * t * m < x + j * m + (p * width p + W) := by
    nlinarith only [h, hw, hsum, D.target, Nat.zero_le (t * a)]
  have hj1 : j + 1 = 2 * t := by
    by_contra hne
    have := Nat.mul_le_mul_right m (show j + 2 ≤ 2 * t by omega)
    rw [Nat.add_mul] at this
    omega
  have hmin : m < x + (p * width p + W) := by
    rw [← hj1, Nat.succ_mul j] at hbnd
    omega
  refine ⟨?_, by omega, ?_⟩
  · have hxv : (x : ZMod p) = v := by
      rw [← hj1, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hlabel
      rw [← hlabel] at he
      exact (add_left_cancel (show (j : ZMod p) * v + x = (j : ZMod p) * v + v from
        eq_sub_iff_add_eq.mp he))
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hxv, ← hlabel, add_comm,
      ← add_one_mul, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hp, ZMod.natCast_self, zero_mul]
  · have hcost : t * a + 2 * t * (p * width p + W) ≤ N := by
      have hs := H.small
      conv_lhs at hs => lhs; rw [hp]
      rw [Nat.succ_mul] at hs
      have := H.floor
      have := H.room
      have := Nat.mul_le_mul_left t D.bit
      omega
    nlinarith only [D.target, hcost, Nat.mul_le_mul_left (2 * t) hmin.le]

theorem classify (hC : C ⊆ Finset.Icc 1 N) (hdiv : ∀ x ∈ C, ¬ p ∣ x)
    (hc : (N + n) / p - m ≤ C.card) :
    ∀ x ∈ C, p ∣ x + n ∧ N < 2 * x ∧ n ≤ 2 * t * x + N := by
  have hshort (B : Finset ℕ) (hB : B ⊆ C) (hb : B.card ≤ t)
      (he : ((∑ b ∈ B, b : ℕ) : ZMod p) = n) : False := by
    have hsum : (∑ b ∈ B, b) ≤ t * N := by
      apply le_trans _ (Nat.mul_le_mul_right N hb)
      simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) N
        (fun b h => (Finset.mem_Icc.mp (hC (hB h))).2)
    have ht := D.large
    have hle : N + W ≤ 2 * m + a := by have := H.top; omega
    nlinarith only [havoid B hB he, hsum, Nat.mul_le_mul_left t hle,
      Nat.le_mul_of_pos_left W (by omega : 0 < t), D.target]
  obtain ⟨v, hv, T, hs, hcard, hT⟩ := near D H.room hC hdiv hc hshort
  exact fun x hx => force D H havoid hv hs hcard hT hx (Finset.mem_Icc.mp (hC hx)).2 (hdiv x hx)

end Erdos361.Reciprocal.OuterPrime
