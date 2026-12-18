module

public import Erdos361.Exact.OuterPrimeAccounting
public import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Only one nonzero residue can occur frequently on a prime ramp -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a : ℕ} {C : Finset ℕ}

private def hits (p : ℕ) (C : Finset ℕ) (k : ℕ) : Finset (ZMod p) :=
  (C.powerset.filter (fun B => B.card ≤ k)).image fun B => ((∑ b ∈ B, b : ℕ) : ZMod p)

private theorem mem_hits {k : ℕ} {u : ZMod p} :
    u ∈ hits p C k ↔ ∃ B ⊆ C, B.card ≤ k ∧ ((∑ b ∈ B, b : ℕ) : ZMod p) = u := by
  simp only [hits, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, and_assoc]

def fiber (C : Finset ℕ) (v : ZMod p) : Finset ℕ := C.filter fun x => (x : ZMod p) = v

private theorem extend {k : ℕ} {v u : ZMod p} (hu : u ∈ hits p C k)
    (hv : v = 0 ∨ k < (fiber C v).card) : u + v ∈ hits p C (k + 1) := by
  obtain ⟨B, hB, hc, rfl⟩ := mem_hits.mp hu
  rcases hv with rfl | hv
  · rw [add_zero]
    exact mem_hits.mpr ⟨B, hB, by omega, rfl⟩
  obtain ⟨x, hx, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt hv)
  obtain ⟨hxC, hxv⟩ := Finset.mem_filter.mp hx
  refine mem_hits.mpr ⟨insert x B, Finset.insert_subset hxC hB, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxB]
    omega
  · rw [Finset.sum_insert hxB, Nat.cast_add, hxv, add_comm]

/-- Two abundant nonzero residues and zero gain two residues per step.
At t steps the available subset sums would cover the target residue. -/
theorem unique_fiber (D : Data p n N t m a)
    (havoid : ∀ B ⊆ C, B.card ≤ t → ((∑ b ∈ B, b : ℕ) : ZMod p) ≠ n)
    {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0)
    (hu' : t ≤ (fiber C u).card) (hv' : t ≤ (fiber C v).card) : u = v := by
  classical
  by_contra hne
  let : NeZero p := ⟨D.prime.ne_zero⟩
  let T : Finset (ZMod p) := {u, v, 0}
  have hc : T.card = 3 := by simp [T, hu, hv, hne]
  have h0 (k : ℕ) : (hits p C k).Nonempty := by
    refine ⟨0, mem_hits.mpr ⟨∅, Finset.empty_subset _, by simp, by simp⟩⟩
  have hp := D.odd
  have hg (k : ℕ) (hk : k ≤ t) : 2 * k + 1 ≤ (hits p C k).card := by
    induction k with
    | zero => simpa using Finset.card_pos.mpr (h0 0)
    | succ k ih =>
      have hs : hits p C k + T ⊆ hits p C (k + 1) := by
        intro z hz
        obtain ⟨w, hw, y, hy, rfl⟩ := Finset.mem_add.mp hz
        refine extend hw ?_
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Or.inr (hk.trans hu')
        · exact Or.inr (hk.trans hv')
        · exact Or.inl rfl
      have hcd := ZMod.cauchy_davenport D.prime (h0 k)
        (show T.Nonempty from Finset.card_pos.mp (by omega))
      have := hcd.trans (Finset.card_le_card hs)
      have := ih (by omega)
      omega
  have hfull : hits p C t = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    have := hg t le_rfl
    have hle := Finset.card_le_univ (hits p C t)
    rw [ZMod.card] at hle
    omega
  obtain ⟨B, hB, hcB, he⟩ := mem_hits.mp (show (n : ZMod p) ∈ hits p C t by simp [hfull])
  exact havoid B hB hcB he

end Erdos361.Reciprocal.OuterPrime
