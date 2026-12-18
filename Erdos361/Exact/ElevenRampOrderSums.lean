module

public import Erdos361.Exact.ElevenRampOrderDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Erdos361.UpperBound.Shared.KneserQuotient

/-!
# Distinct representatives of residue sums modulo eleven

Each available nonzero residue has ten possible representatives
below its assigned bound. A residue sum using at most ten choices
can therefore be lifted to a sum of distinct terms of the prefix.
-/

@[expose] public section

open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

/-- Select a fresh representative for each nonzero choice. -/
private theorem eleven_lift {m : ℕ} {A : Finset ℕ} {T : Fin m → ℕ} {r : Fin m → ZMod 11}
    (hm : m ≤ 10)
    (h : ∀ i, r i ≠ 0 → 10 ≤ ((elevenOrderClass A (r i)).filter fun x => x ≤ T i).card)
    (s : Finset (Fin m)) :
    ∃ B ⊆ A, B.card ≤ s.card ∧ (∀ x ∈ B, ¬ 11 ∣ x) ∧
      ((∑ x ∈ B, x : ℕ) : ZMod 11) = ∑ i ∈ s, r i ∧ (∑ x ∈ B, x) ≤ ∑ i ∈ s, T i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B, hB, hcard, hne, hsum, hle⟩ := ih
    have htop := Finset.card_le_univ (insert i s)
    rw [Finset.card_insert_of_notMem hi, Fintype.card_fin] at htop
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Finset.sum_insert hi]
    by_cases hz : r i = 0
    · rw [hz, zero_add]
      exact ⟨B, hB, by omega, hne, hsum, by omega⟩
    obtain ⟨x, hx, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((show B.card < 10 by omega).trans_le (h i hz))
    obtain ⟨hx, hxle⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxmod⟩ := Finset.mem_filter.mp hx
    refine ⟨insert x B, Finset.insert_subset hxA hB, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxB]
      omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact fun hd => hz (hxmod.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
      · exact hne y hy
    · rw [Finset.sum_insert hxB, Nat.cast_add, hxmod, hsum]
    · rw [Finset.sum_insert hxB]
      exact Nat.add_le_add hxle hle

/-- If the sum of the numbers of nonzero choices reaches ten,
Cauchy–Davenport covers the target residue. The assigned bounds
must then leave too little room for completing the deficit. -/
theorem eleven_order_sum {v m : ℕ} {A : Finset ℕ}
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 11 ∣ x) → (∑ x ∈ B, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ B, x) + v / 100000000 ≤ 10 * v → False)
    (S : Fin m → Finset (ZMod 11)) (T : Fin m → ℕ) (hm : 1 ≤ m) (hm' : m ≤ 10)
    (hcard : 10 ≤ ∑ i, (S i).card) (hzero : ∀ i, 0 ∉ S i)
    (hsmall : ∀ i, ∀ z ∈ S i, 10 ≤ ((elevenOrderClass A z).filter fun x => x ≤ T i).card) :
    10 * v < (∑ i, T i) + v / 100000000 := by
  let X (i : Fin m) := insert (0 : ZMod 11) (S i)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcd := Shared.cauchyDavenportMulti 11 m X hm (fun i => ⟨0, Finset.mem_insert_self _ _⟩)
  have hsum : (∑ i, (X i).card) = (∑ i, (S i).card) + m := by
    simp [X, Finset.card_insert_of_notMem (hzero _), Finset.sum_add_distrib]
  have hfull : sumFinset X = Finset.univ := by
    apply Finset.eq_univ_of_card
    have htop := Finset.card_le_univ (sumFinset X)
    rw [ZMod.card] at htop ⊢
    omega
  have hhit : ((10 * v : ℕ) : ZMod 11) ∈ sumFinset X := by simp [hfull]
  obtain ⟨r, hr, htarget⟩ := (mem_sumFinset_iff _ _).mp hhit
  obtain ⟨B, hB, _, hne, hsum, hle⟩ := eleven_lift (r := r) (T := T) (A := A) hm'
    (fun i hi => hsmall i _ ((Finset.mem_insert.mp (hr i)).resolve_left hi)) Finset.univ
  by_contra! h
  exact hforbid B hB hne ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hsum.trans htarget)) (by omega)

end Erdos361.Reciprocal
