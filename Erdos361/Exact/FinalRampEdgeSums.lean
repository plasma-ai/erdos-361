module

public import Erdos361.Exact.FinalRampEdgeCounts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.BigOperators.Fin

/-!
# Distinct representatives of residue sums at the last two switches

Each available nonzero residue has twelve possible representatives
below its assigned bound. A residue sum using at most twelve choices
can therefore be lifted to a sum of distinct terms of the prefix.
-/

@[expose] public section

open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

/-- Select a fresh representative for each nonzero choice. -/
private theorem final_order_lift {p m : ℕ} {A : Finset ℕ} {T : Fin m → ℕ} {r : Fin m → ZMod p}
    (hm : m ≤ 12)
    (h : ∀ i, r i ≠ 0 → 12 ≤ ((finalOrderClass A (r i)).filter fun x => x ≤ T i).card)
    (s : Finset (Fin m)) :
    ∃ B ⊆ A, B.card ≤ s.card ∧ (∀ x ∈ B, ¬ p ∣ x) ∧
      ((∑ x ∈ B, x : ℕ) : ZMod p) = ∑ i ∈ s, r i ∧ (∑ x ∈ B, x) ≤ ∑ i ∈ s, T i := by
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
      ((show B.card < 12 by omega).trans_le (h i hz))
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

/-- If the sum of the numbers of nonzero choices reaches p - 1,
Cauchy–Davenport covers the target residue. The assigned bounds
must then leave too little room for completing the deficit. -/
private theorem final_order_sum {p v n m : ℕ} [Fact (Nat.Prime p)] {A : Finset ℕ}
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ p ∣ x) → (∑ x ∈ B, x) ≡ n [MOD p] →
      (∑ x ∈ B, x) + v / 100000000 ≤ n → False)
    (S : Fin m → Finset (ZMod p)) (T : Fin m → ℕ) (hm : 1 ≤ m) (hm' : m ≤ 12)
    (hcard : p - 1 ≤ ∑ i, (S i).card) (hzero : ∀ i, 0 ∉ S i)
    (hsmall : ∀ i, ∀ z ∈ S i, 12 ≤ ((finalOrderClass A z).filter fun x => x ≤ T i).card) :
    n < (∑ i, T i) + v / 100000000 := by
  let X (i : Fin m) := insert (0 : ZMod p) (S i)
  have hcd := Shared.cauchyDavenportMulti p m X hm (fun i => ⟨0, Finset.mem_insert_self _ _⟩)
  have hsum : (∑ i, (X i).card) = (∑ i, (S i).card) + m := by
    simp [X, Finset.card_insert_of_notMem (hzero _), Finset.sum_add_distrib]
  have hfull : sumFinset X = Finset.univ := by
    apply Finset.eq_univ_of_card
    have htop := Finset.card_le_univ (sumFinset X)
    rw [ZMod.card] at htop ⊢
    omega
  have hhit : ((n : ℕ) : ZMod p) ∈ sumFinset X := by simp [hfull]
  obtain ⟨r, hr, htarget⟩ := (mem_sumFinset_iff _ _).mp hhit
  obtain ⟨B, hB, _, hne, hsum, hle⟩ := final_order_lift (r := r) (T := T) (A := A) hm'
    (fun i hi => hsmall i _ ((Finset.mem_insert.mp (hr i)).resolve_left hi)) Finset.univ
  by_contra! h
  exact hforbid B hB hne ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hsum.trans htarget)) (by omega)

/-- The cost of a word using a copies of S and b copies of T. -/
theorem final_order_mixed {p v n : ℕ} [Fact (Nat.Prime p)] {A : Finset ℕ}
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ p ∣ x) → (∑ x ∈ B, x) ≡ n [MOD p] →
      (∑ x ∈ B, x) + v / 100000000 ≤ n → False)
    {R S T : Finset (ZMod p)} {f : ZMod p → ℕ}
    (hz : 0 ∉ R)
    (hc : ∀ z ∈ R, 12 ≤ ((finalOrderClass A z).filter fun x => x ≤ f z).card)
    (hS : S ⊆ R) (hT : T ⊆ R) {x y : ℕ}
    (hX : ∀ z ∈ S, f z ≤ x) (hY : ∀ z ∈ T, f z ≤ y)
    (a b : ℕ) (hlo : 1 ≤ a + b) (hhi : a + b ≤ 12)
    (hcard : p - 1 ≤ a * S.card + b * T.card) :
    n < a * x + b * y + v / 100000000 := by
  let U := Fin.append (fun _ : Fin a => S) (fun _ : Fin b => T)
  let V := Fin.append (fun _ : Fin a => x) (fun _ : Fin b => y)
  have hsum : p - 1 ≤ ∑ i, (U i).card := by
    rw [Fin.sum_univ_add]
    simpa [U] using hcard
  have hs (i : Fin (a + b)) : U i ⊆ R ∧ ∀ z ∈ U i, f z ≤ V i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [U, V] using And.intro hS hX
    · simpa [U, V] using And.intro hT hY
  have h := final_order_sum hforbid U V hlo hhi hsum (fun i h => hz ((hs i).1 h)) (by
    intro i z h
    apply (hc z ((hs i).1 h)).trans
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw, hl⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw, hl.trans ((hs i).2 z h)⟩)
  rw [Fin.sum_univ_add] at h
  simpa [V] using h

end Erdos361.Reciprocal
