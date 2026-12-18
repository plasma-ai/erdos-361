module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Lower bounds on the ordered thresholds at the two final switches

The cost of covering the target residue with members of the first
few classes gives a lower bound on the sum of the thresholds.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Order the thresholds by removing a largest term at each step. -/
theorem final_order_ranks {α : Type} (R : Finset α) (f : α → ℕ) :
    ∃ t : ℕ → ℕ, (∑ i ∈ Finset.range (R.card + 1), t i) = ∑ z ∈ R, f z ∧
      ∀ i, 1 ≤ i → i ≤ R.card → ∃ S ⊆ R, S.card = i ∧ ∀ z ∈ S, f z ≤ t i := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with h | h
    · subst R
      exact ⟨fun _ => 0, by simp; omega⟩
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image R f h
    obtain ⟨u, hu, hr⟩ := ih _ (Finset.erase_ssubset hz)
    have hc := Finset.card_erase_of_mem hz
    have hp := Finset.card_pos.mpr h
    let t (i : ℕ) := if i = R.card then f z else u i
    refine ⟨t, ?_, ?_⟩
    · rw [show (R.erase z).card + 1 = R.card by omega] at hu
      have he : (∑ i ∈ Finset.range R.card, t i) = ∑ i ∈ Finset.range R.card, u i := by
        exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_range.mp hi).ne
      rw [Finset.sum_range_succ, he, hu, show t R.card = f z from ite_eq_left rfl]
      exact Finset.sum_erase_add _ _ hz
    intro i hi hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨R, Finset.Subset.rfl, rfl, by simpa [t] using hm⟩
    obtain ⟨S, hS, hcard, hb⟩ := hr i hi (by omega)
    exact ⟨S, hS.trans (Finset.erase_subset _ _), hcard, by simpa [t, hlt.ne] using hb⟩

/-- A competitive prefix cannot have even its first threshold above the short range. -/
theorem final_order_costs {r v N m : ℕ} {t : ℕ → ℕ}
    (hr : r = 10 ∨ r = 12) (hv : 1000000000000 ≤ v)
    (hN : (r / 2 - 1) * v + v / 100 ≤ N) (hm : 2 * m < r)
    (hs : (r / 2 - 1) * N + (∑ i ∈ Finset.range (m + 1), t i) ≤
      m * (N + (r + 1) * 12) + ((r / 2 - 1) * (r / 2) / 2) * v + 2300)
    (hfirst : 1 ≤ m → v + v / 100000 < t 1)
    (hcost : ∀ i j a b : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      1 ≤ a + b → a + b ≤ 12 → r ≤ a * i + b * j →
      r * v < a * t i + b * t j + v / 100000000) :
    False := by
  by_cases h0 : m = 0
  · subst m
    rcases hr with rfl | rfl <;> norm_num at hN hs <;> omega
  have h1 := hfirst (by omega)
  by_cases hm1 : m = 1
  · subst m
    rcases hr with rfl | rfl <;> norm_num [Finset.sum_range_succ] at hN hs <;> omega
  have cost (i j a b : ℕ) (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m)
      (hab : 1 ≤ a + b ∧ a + b ≤ 12 ∧ r ≤ a * i + b * j) :=
    hcost i j a b hi.1 hi.2 hj.1 hj.2 hab.1 hab.2.1 hab.2.2
  rcases hr with rfl | rfl
  · have h2 := cost 2 2 5 0 (by omega) (by omega) (by decide)
    by_cases hm2 : m = 2
    · subst m
      norm_num [Finset.sum_range_succ] at hN hs
      omega
    have h3 := cost 2 3 2 2 (by omega) (by omega) (by decide)
    by_cases hm3 : m = 3
    · subst m
      norm_num [Finset.sum_range_succ] at hN hs
      omega
    have h4 := cost 3 4 2 1 (by omega) (by omega) (by decide)
    have h4' := cost 2 4 1 2 (by omega) (by omega) (by decide)
    rw [show m = 4 by omega] at hs
    norm_num [Finset.sum_range_succ] at hN hs
    omega
  · have h2 := cost 2 2 6 0 (by omega) (by omega) (by decide)
    by_cases hm2 : m = 2
    · subst m
      norm_num [Finset.sum_range_succ] at hN hs
      omega
    have h3 := cost 3 3 4 0 (by omega) (by omega) (by decide)
    by_cases hm3 : m = 3
    · subst m
      norm_num [Finset.sum_range_succ] at hN hs
      omega
    have h4 := cost 4 4 3 0 (by omega) (by omega) (by decide)
    by_cases hm4 : m = 4
    · subst m
      norm_num [Finset.sum_range_succ] at hN hs
      omega
    have h5 := cost 2 5 1 2 (by omega) (by omega) (by decide)
    rw [show m = 5 by omega] at hs
    norm_num [Finset.sum_range_succ] at hN hs
    omega

end Erdos361.Reciprocal
