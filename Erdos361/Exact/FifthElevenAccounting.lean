module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting the two progressions modulo eleven -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Bound the terms above an arbitrary cutoff in the nonzero class
by mapping them to their indices in the progression. -/
theorem fifth_eleven_accounting_at {n N : ℕ} {A : Finset ℕ} (t : ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hclass : ∀ x ∈ A, 11 ∣ x ∨ 11 ∣ x + n) :
    A.card + (multiplesInInterval N 11 \ A).card ≤ N / 11 + ((N + n) / 11 - (t + n) / 11) +
      ((A.filter (fun x => ¬ 11 ∣ x)).filter (· ≤ t)).card := by
  let T := A.filter (fun x => ¬ 11 ∣ x)
  let E := T.filter (· ≤ t)
  let F := T.filter (fun x => ¬ x ≤ t)
  have hF : F.card ≤ (N + n) / 11 - ((t + n) / 11) := by
    let f (x : ℕ) := (x + n) / 11
    have hmaps : Set.MapsTo f F (Finset.Ioc ((t + n) / 11) ((N + n) / 11)) := by
      intro x hx
      obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxA, hx11⟩ := Finset.mem_filter.mp hxT
      have hdiv := (hclass x hxA).resolve_left hx11
      have hxN := (Finset.mem_Icc.mp (hA hxA)).2
      apply Finset.mem_Ioc.mpr
      unfold f
      omega
    have hinj : Set.InjOn f F := by
      intro x hx y hy heq
      have hdiv (z : ℕ) (hz : z ∈ F) : 11 ∣ z + n := by
        obtain ⟨hzA, hz11⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
        exact (hclass z hzA).resolve_left hz11
      have hx11 := hdiv x hx
      have hy11 := hdiv y hy
      unfold f at heq
      omega
    simpa only [Nat.card_Ioc] using Finset.card_le_card_of_injOn f hmaps hinj
  have hm : A.filter (fun x => 11 ∣ x) ⊆ multiplesInInterval N 11 ∩ A := by
    intro x hx
    obtain ⟨hxA, hdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hxA)
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x / 11, Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩, Nat.mul_div_cancel' hdiv⟩, hxA⟩
  have hmul := Finset.card_le_card hm
  have hholes := Finset.card_sdiff_add_card_inter (multiplesInInterval N 11) A
  rw [multiplesInInterval_card N (by decide)] at hholes
  have hsplit : (A.filter (fun x => 11 ∣ x)).card + T.card = A.card :=
    A.card_filter_add_card_filter_not (fun x => 11 ∣ x)
  have hsplit' : E.card + F.card = T.card := T.card_filter_add_card_filter_not (· ≤ t)
  change A.card + _ ≤ _ + E.card
  omega

end Erdos361.Reciprocal
