module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Prefix sums of small distinct terms

Crossing a threshold with terms at most `B` overshoots it by less than `B`.
The triangular lower bound makes this applicable to the low interval in
[Davis's proof, §4](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md).
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Distinct positive integers sum to at least the triangular number of their count. -/
private theorem triangular_le_sum {E : Finset ℕ} (hE : ∀ x ∈ E, 0 < x) :
    E.card * (E.card + 1) ≤ 2 * ∑ x ∈ E, x := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert x E hmax ih =>
    have hx : x ∉ E := fun h => (Nat.lt_irrefl x) (hmax x h)
    have hxpos := hE x (Finset.mem_insert_self x E)
    have hpos (y : ℕ) (hy : y ∈ E) := hE y (Finset.mem_insert_of_mem hy)
    have hsub : E ⊆ Finset.Icc 1 (x - 1) := fun y hy =>
      Finset.mem_Icc.mpr ⟨hpos y hy, Nat.le_sub_one_of_lt (hmax y hy)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
    nlinarith only [ih hpos, show E.card + 1 ≤ x by omega]

/-- Stop at the first partial sum reaching `t` in increasing order. -/
private theorem exists_crossing_sum {E : Finset ℕ} {B t : ℕ} (hE : E ⊆ Finset.Icc 1 B)
    (ht : 0 < t) (hs : t ≤ ∑ x ∈ E, x) :
    ∃ S ⊆ E, t ≤ (∑ x ∈ S, x) ∧ (∑ x ∈ S, x) ≤ t - 1 + B := by
  induction E using Finset.induction_on_max with
  | empty => simp at hs; omega
  | insert x E hmax ih =>
    by_cases h : t ≤ ∑ y ∈ E, y
    · have hsub := Finset.subset_insert x E
      obtain ⟨S, hS, hlo, hhi⟩ := ih (hsub.trans hE) h
      exact ⟨S, hS.trans hsub, hlo, hhi⟩
    · have hx : x ∉ E := fun h => (Nat.lt_irrefl x) (hmax x h)
      have hxB := (Finset.mem_Icc.mp (hE (Finset.mem_insert_self x E))).2
      refine ⟨insert x E, Finset.Subset.refl _, hs, ?_⟩
      rw [Finset.sum_insert hx]
      omega

/-- If `E` has `r` more members than `L`, a prefix reaches `z + 2r - 1`
with an overshoot of at most `B - 1`. -/
theorem exists_prefix_sum {E : Finset ℕ} {B L z : ℕ} (hE : E ⊆ Finset.Icc 1 B)
    (hz : z < (L + 1) * (L + 2) / 2) (he : L < E.card) :
    ∃ S ⊆ E, z + 2 * (E.card - L) - 1 ≤ (∑ x ∈ S, x) ∧
      (∑ x ∈ S, x) ≤ z + 2 * (E.card - L) - 2 + B := by
  have hsum := triangular_le_sum (E := E) (fun x hx => (Finset.mem_Icc.mp (hE hx)).1)
  have hgrowth : (L + 1) * (L + 2) + 4 * (E.card - L - 1) ≤ E.card * (E.card + 1) := by
    have h (e : ℕ) (he : L + 1 ≤ e) :
        (L + 1) * (L + 2) + 4 * (e - L - 1) ≤ e * (e + 1) := by
      induction e, he using Nat.le_induction with
      | base => simp
      | succ e he ih =>
        rw [show e + 1 - L - 1 = e - L - 1 + 1 by omega]
        nlinarith
    exact h _ he
  have htarget : z + 2 * (E.card - L) - 1 ≤ ∑ x ∈ E, x := by omega
  simpa only [Nat.sub_sub] using exists_crossing_sum hE (by omega) htarget

end Erdos361.Reciprocal
