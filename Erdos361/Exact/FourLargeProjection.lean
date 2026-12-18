module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A7.Projection
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases

/-!
# Three projected copies of a prefix at the quarter bound

At order eight, a support containing zero and two different nonzero
labels has both two and six in its triple. This makes the physical
packing bound strict even at the scale s / 3.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem four_eight {n : ℕ} (h30 : 30 ∣ n) (h4 : ¬ 4 ∣ n) (C : Finset (ZMod 8))
    (h0 : 0 ∈ C) (hmiss : (n : ZMod 8) ∉ C + C + C) : C.card ≤ 2 := by
  have hn : (n : ZMod 8) = 2 ∨ (n : ZMod 8) = 6 := by
    rw [← ZMod.natCast_mod n 8]
    rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with h | h <;> simp [h]
  have key : ∀ x y z : ZMod 8, x ≠ 0 → y ≠ 0 → x ≠ y → z = 2 ∨ z = 6 →
      z = x ∨ z = y ∨ z = x + x ∨ z = y + y ∨ z = x + y ∨ z = x + x + x ∨
      z = y + y + y ∨ z = x + x + y ∨ z = y + y + x := by decide +kernel
  have hone : (C.erase 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx0, hxc⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy0, hyc⟩ := Finset.mem_erase.mp hy
    by_contra h
    apply hmiss
    rcases key x y n hx0 hy0 h hn with h | h | h | h | h | h | h | h | h <;> rw [h]
    · simpa using Finset.add_mem_add (Finset.add_mem_add hxc h0) h0
    · simpa using Finset.add_mem_add (Finset.add_mem_add hyc h0) h0
    · simpa using Finset.add_mem_add (Finset.add_mem_add hxc hxc) h0
    · simpa using Finset.add_mem_add (Finset.add_mem_add hyc hyc) h0
    · simpa using Finset.add_mem_add (Finset.add_mem_add hxc hyc) h0
    · exact Finset.add_mem_add (Finset.add_mem_add hxc hxc) hxc
    · exact Finset.add_mem_add (Finset.add_mem_add hyc hyc) hyc
    · exact Finset.add_mem_add (Finset.add_mem_add hxc hxc) hyc
    · exact Finset.add_mem_add (Finset.add_mem_add hyc hyc) hxc
  rw [Finset.card_erase_of_mem h0] at hone
  omega

/-- The same quotient controls the projected mass and the physical prefix.
Its support has strictly fewer than three eighths of the labels. -/
theorem four_large_projection {S : AddSubmonoid ℕ} {n y E : ℕ}
    (h30 : 30 ∣ n) (h4 : ¬ 4 ∣ n) (hyS : y ∈ S) (hy : 0 < y)
    (hn : n ∉ S) (hbudget : 3 * E < n + y) :
    ∃ e : ℕ, 0 < e ∧ 3 * e * (rowResidues S y E).card ≤ (e + 1) * y ∧
      semigroupPrefixCard S E * e ≤ (3 * e - 1) / 8 * (E - leastPositive S + e) := by
  classical
  have : NeZero y := ⟨hy.ne'⟩
  let D (_ : Fin 3) := rowResidues S y E
  have ht : ∑ _ : Fin 3, E + 1 ≤ n + y := by simpa using hbudget
  have hmiss : (n : ZMod y) ∉ OpenMathAgents.sumFinset D :=
    Shared.wordOmission S n y 3 (fun _ => E) hn hyS hy ht
  obtain ⟨e, hey, he, hiff, -, -, hrank, hcap⟩ :=
    Shared.kneserZModQuotient y 3 D (by decide) fun _ => ⟨0, zero_mem_rowResidues _ _ _⟩
  let C := Row13.largeSupport S y E e
  have h0 : (0 : ZMod e) ∈ C := by
    simpa using A7.mem_largeSupport (E := E) hey S.zero_mem (Nat.zero_le E)
  have htriple := hmiss
  rw [hiff, ZMod.cast_natCast hey n] at htriple
  change (n : ZMod e) ∉ ((0 + C) + C) + C at htriple
  rw [zero_add] at htriple
  have hmiss30 : ¬ e ∣ 30 := by
    intro he30
    apply htriple
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (he30.trans h30)]
    simpa using Finset.add_mem_add (Finset.add_mem_add h0 h0) h0
  have h8 : e = 8 → C.card ≤ 2 := by
    rintro rfl
    exact four_eight h30 h4 C h0 htriple
  have hr := hrank n hmiss
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hr
  change C.card + (C.card + C.card) + 2 ≤ e + 3 at hr
  refine ⟨e, he, ?_, ?_⟩
  · have hcap' : (rowResidues S y E).card * e ≤ C.card * y := hcap 0
    rw [Nat.mul_assoc, Nat.mul_comm e]
    exact (Nat.mul_le_mul_left 3 hcap').trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
  · have hlt : 8 * C.card < 3 * e := by
      by_cases h : 9 ≤ e
      · omega
      have h8' : e ≤ 8 := by omega
      interval_cases e <;> omega
    exact (A7.prefix_card_mul_le he hey).trans
      (Nat.mul_le_mul_right _ (show C.card ≤ (3 * e - 1) / 8 by omega))

end Erdos361.Reciprocal
