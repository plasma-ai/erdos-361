module

public import Erdos361.Exact.OuterPrimeProgression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A prefix witness on the prime ramp -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a : ℕ} (D : Data p n N t m a)
include D

/-- The smallest 2t terms of the shifted progression already exceed n. -/
private theorem segment_sum {B : Finset ℕ} (hc : B.card = 2 * t)
    (hB : ∀ x ∈ B, p ∣ x + n ∧ p * (m + 1 - (t - a)) ≤ x + n) :
    n < ∑ x ∈ B, x := by
  let j := m + 1 - (t - a)
  let f (x : ℕ) := x + n - p * j
  have he (x : ℕ) (hx : x ∈ B) : f x + p * j = x + n :=
    Nat.sub_add_cancel (hB x hx).2
  have hi : Set.InjOn f B := by
    intro x hx y hy h
    have := he x hx
    have := he y hy
    omega
  have hs := spacing (p := p) hi (fun x hx => Nat.dvd_sub (hB x hx).1 (dvd_mul_right _ j)) hc.ge
  have hsum := Finset.sum_congr (Finset.Subset.antisymm (Finset.Subset.refl B)
    (Finset.Subset.refl B)) he
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, hc] at hsum
  have hp := D.odd
  have ht := D.large
  have ha := D.bit
  have hm : t ≤ m := by nlinarith [D.size]
  have hj : j + t = m + 1 + a := by unfold j; omega
  have hpos : 0 < p * t := Nat.mul_pos D.prime.pos (by omega)
  have hn : p * n = n + 2 * t * n := by rw [hp]; ring
  have hgap : p * n + 2 * (p * t) ≤ 2 * t * (p * j) + p * (2 * t * t) := by
    rw [D.target]
    nlinarith only [congrArg (fun z => 2 * t * p * z) hj, Nat.zero_le (p * t * a)]
  omega

theorem lower : outerPrimeLow p N n ≤ intervalMaximumSize N n := by
  obtain ⟨R, hR, hc, hr⟩ := D.segment (Nat.sub_le t a)
  let A := multiplesInInterval N p ∪ R
  have hsize : A.card = outerPrimeLow p N n := by
    rw [Finset.card_union_of_disjoint (D.disjoint fun x hx => (hr x hx).1),
      multiplesInInterval_card N D.prime.pos, hc, outerPrimeLow, outerPrimeCount,
      D.round.1, D.round.2]
    have := D.bit
    have := D.large
    have := D.odd
    have := D.endpoints
    rw [show p / 2 = t by omega, Nat.add_sub_assoc (by omega : a ≤ t), add_assoc]
  rw [← hsize]
  apply le_intervalMaximumSize (Finset.union_subset (multiplesInInterval_subset N D.prime.pos) hR)
  intro B hB hsum
  let T := B.filter fun x => ¬ p ∣ x
  have hT : T ⊆ R := by
    intro x hx
    obtain ⟨hxB, hxnd⟩ := Finset.mem_filter.mp hx
    refine (Finset.mem_union.mp (Finset.mem_powerset.mp hB hxB)).resolve_left ?_
    intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hxnd (dvd_mul_right _ _)
  have hdiv : p ∣ ∑ x ∈ B, (x + if ¬ p ∣ x then n else 0) := by
    apply Finset.dvd_sum
    intro x hx
    split
    · rename_i h
      exact (hr _ (hT (Finset.mem_filter.mpr ⟨hx, h⟩))).1
    · rename_i h
      exact dvd_add (not_not.mp h) (dvd_zero _)
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Nat.add_comm, ← Nat.succ_mul] at hdiv
  have hd : p ∣ T.card + 1 := (D.prime.dvd_mul.mp hdiv).resolve_right D.nd
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have := D.odd
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (show 2 * t ≤ T.card by omega)
  exact (segment_sum D hcard (fun x hx => hr x (hT (hC hx)))).not_ge
    ((Finset.sum_le_sum_of_subset (f := fun x => x) (hC.trans (Finset.filter_subset _ B))).trans_eq
      hsum)

end Erdos361.Reciprocal.OuterPrime
