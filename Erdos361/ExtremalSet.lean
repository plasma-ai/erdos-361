module

public import Erdos361.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace Erdos361

/-- Removing `n` from the upper interval starting at `⌈n/2⌉` gives an avoiding set.
Every pair of distinct elements has sum strictly greater than `n`. -/
theorem exists_avoiding_set_card (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ Avoids A n ∧ A.card = m - (n + 1) / 2 := by
  let I := Finset.Icc ((n + 1) / 2) m
  have hnI : n ∈ I := Finset.mem_Icc.mpr ⟨by omega, hnm⟩
  refine ⟨I.erase n, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  · intro B hB
    have hsub := Finset.mem_powerset.mp hB
    by_cases hpair : 1 < B.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hpair
      have ha' := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase (hsub ha))).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase (hsub hb))).1
      have hpairSub : ({a, b} : Finset ℕ) ⊆ B := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · exact (Finset.mem_singleton.mp hx) ▸ hb
      have hsum := Finset.sum_le_sum_of_subset (f := id) hpairSub
      simp [hab] at hsum
      omega
    · by_cases hempty : B.card = 0
      · obtain rfl := Finset.card_eq_zero.mp hempty
        simpa using hn.ne
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
        have ha := (Finset.mem_erase.mp (hsub (Finset.mem_singleton_self a))).1
        simpa using ha
  · rw [Finset.card_erase_of_mem hnI, Nat.card_Icc]
    omega

end Erdos361
