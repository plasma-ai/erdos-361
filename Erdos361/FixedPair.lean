module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

public section

namespace Erdos361

/-- With two specified entries equal, a zero-sum tuple is determined by
the other entries after omitting one copy and one further coordinate. -/
theorem card_zeroSum_fixedPair_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin k → G)).filter
      (fun x => (∑ l, x l) = 0 ∧ x i = x j)).card ≤ Fintype.card G ^ (k - 2) := by
  classical
  have hi : i ∈ (Finset.univ : Finset (Fin k)).erase j := by simp [hij]
  have hthird : 0 < (((Finset.univ : Finset (Fin k)).erase j).erase i).card := by
    rw [Finset.card_erase_of_mem hi, Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hthird
  obtain ⟨hti, ht⟩ := Finset.mem_erase.mp ht
  have htj := (Finset.mem_erase.mp ht).1
  let keep := ((Finset.univ : Finset (Fin k)).erase t).erase j
  let restrict (x : Fin k → G) (a : ↥keep) := x a
  have hcard : keep.card = k - 2 := by
    simp [keep, Finset.card_erase_of_mem, htj.symm, Nat.sub_sub]
  have hinj : ((Finset.univ.filter (fun x : Fin k → G =>
      (∑ l, x l) = 0 ∧ x i = x j)) : Set (Fin k → G)).InjOn restrict := by
    intro x hx y hy hxy
    obtain ⟨hsx, hxij⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hsy, hyij⟩ := (Finset.mem_filter.mp hy).2
    have hagree {a : Fin k} (hat : a ≠ t) (haj : a ≠ j) : x a = y a :=
      congrFun hxy (⟨a, by simp [keep, hat, haj]⟩ : ↥keep)
    have hagree' {a : Fin k} (hat : a ≠ t) : x a = y a := by
      by_cases haj : a = j
      · subst a
        rw [← hxij, ← hyij]
        exact hagree hti.symm hij
      · exact hagree hat haj
    have hsum : ∑ a ∈ Finset.univ.erase t, x a = ∑ a ∈ Finset.univ.erase t, y a :=
      Finset.sum_congr rfl fun a ha => hagree' (Finset.mem_erase.mp ha).1
    funext a
    by_cases hat : a = t
    · subst a
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ t), hsum] at hsx
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ t)] at hsy
      exact add_right_cancel (hsx.trans hsy.symm)
    · exact hagree' hat
  have hbound := Finset.card_le_card_of_injOn restrict
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcard] using hbound

end Erdos361
