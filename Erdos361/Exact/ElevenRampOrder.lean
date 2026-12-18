module

public import Erdos361.Exact.ElevenRampOrderCounts
import Erdos361.Exact.ElevenRampOrderSums
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# The first nonzero class at three tenths

Order classes by the upper bound for their tenth term. Three
choices from four classes would cover the target below its value,
so at most three classes matter. Five choices from two classes
bound the second term threshold. With three classes, two choices
from each of the first two and first three suffice instead.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A competitive prefix contains ten terms of the same nonzero
residue no later than v + v / 100000. -/
theorem eleven_order {v : ℕ} {A : Finset ℕ} (hv : 1000000000000 ≤ v)
    (hA : A ⊆ Finset.Icc 1 (3 * v)) (hsize : 6 * v / 11 ≤ A.card + 10)
    (hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 11 ∣ x) → (∑ x ∈ B, x) ≡ 10 * v [MOD 11] →
      (∑ x ∈ B, x) + v / 100000000 ≤ 10 * v → False) :
    ∃ (x : ℕ) (B : Finset ℕ), ¬ 11 ∣ x ∧ 10 ≤ B.card ∧ B ⊆ A ∧
      ∀ y ∈ B, y ≡ x [MOD 11] ∧ y ≤ v + v / 100000 := by
  let R := elevenRich A
  let c (z : ZMod 11) := (elevenOrderClass A z).card
  let T (z : ZMod 11) := 3 * v + 110 - 11 * c z
  have hz : (0 : ZMod 11) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hsmall {z : ZMod 11} (hr : z ∈ R) {u : ℕ} (hu : T z ≤ u) :
      10 ≤ ((elevenOrderClass A z).filter fun x => x ≤ u).card := by
    apply (eleven_tenth hA hr).trans
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx, hxt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, hxt.trans hu⟩
  by_contra hfail
  have hcost (z : ZMod 11) (hr : z ∈ R) :
      T z + 11 * c z = 3 * v + 110 ∧ v + v / 100000 < T z := by
    have hlt : v + v / 100000 < T z := by
      by_contra! h
      apply hfail
      refine ⟨z.val, _, ?_, hsmall hr h, ?_, ?_⟩
      · intro hd
        exact (Finset.mem_filter.mp hr).2.1
          ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      · intro y hy
        obtain ⟨hy, yle⟩ := Finset.mem_filter.mp hy
        exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp
          ((Finset.mem_filter.mp hy).2.trans (ZMod.natCast_zmod_val z).symm), yle⟩
    exact ⟨by unfold T at *; omega, hlt⟩
  have htotal : 3 * v ≤ 11 * (∑ z ∈ R, c z) + 1500 := eleven_total hA hsize
  have hmany : 2 ≤ R.card := by
    by_contra! h
    have hsum : 11 * (∑ z ∈ R, c z) ≤ R.card * (2 * v + 110) := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hr => by have := hcost z hr; omega
    have hle := Nat.mul_le_mul_right (2 * v + 110) (by omega : R.card ≤ 1)
    omega
  have hfew : R.card ≤ 3 := by
    by_contra! h
    have h := eleven_order_sum hforbid (fun _ : Fin 3 => R) (fun _ => 3 * v) (by decide)
      (by decide) (by simp; omega) (fun _ => hz) fun _ z hr =>
        hsmall hr (by have := (Finset.mem_filter.mp hr).2.2; unfold T c; omega)
    simp at h
    omega
  obtain ⟨z, hzR, hzmax⟩ := Finset.exists_max_image R T (Finset.card_pos.mp (by omega))
  let P := R.erase z
  have hP : P ⊆ R := Finset.erase_subset _ _
  have hcardP : P.card = R.card - 1 := Finset.card_erase_of_mem hzR
  have hsum : (∑ y ∈ P, c y) + c z = ∑ y ∈ R, c y := Finset.sum_erase_add _ _ hzR
  have hcostz := hcost z hzR
  by_cases htwo : R.card = 2
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : P.card = 1)
    have hcostx := hcost x (hP (by simp [hx]))
    rw [hx, Finset.sum_singleton] at hsum
    have h := eleven_order_sum hforbid (fun _ : Fin 5 => R) (fun _ => T z) (by decide)
      (by decide) (by simp [htwo]) (fun _ => hz) fun _ y hr => hsmall hr (hzmax y hr)
    simp at h
    omega
  have hthree : R.card = 3 := by omega
  obtain ⟨y, hyP, hymax⟩ := Finset.exists_max_image P T (Finset.card_pos.mp (by omega))
  have hcosty := hcost y (hP hyP)
  have hsum' := Finset.sum_erase_add P c hyP
  have hcard := Finset.card_erase_of_mem hyP
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (P.erase y).card = 1)
  have hcostx := hcost x (hP (Finset.mem_of_mem_erase (by simp [hx] : x ∈ P.erase y)))
  rw [hx, Finset.sum_singleton] at hsum'
  have hzP : 0 ∉ P := fun h => hz (hP h)
  have h := eleven_order_sum hforbid (![P, P, R, R] : Fin 4 → Finset (ZMod 11))
    ![T y, T y, T z, T z] (by decide) (by decide) (by
      rw [Fin.sum_univ_four]
      change 10 ≤ P.card + P.card + R.card + R.card
      omega) (by intro i; fin_cases i <;> first | exact hzP | exact hz) (by
      intro i
      fin_cases i
      · exact fun w hr => hsmall (hP hr) (hymax w hr)
      · exact fun w hr => hsmall (hP hr) (hymax w hr)
      · exact fun w hr => hsmall hr (hzmax w hr)
      · exact fun w hr => hsmall hr (hzmax w hr))
  rw [Fin.sum_univ_four] at h
  change 10 * v < T y + T y + T z + T z + v / 100000000 at h
  omega

end Erdos361.Reciprocal
