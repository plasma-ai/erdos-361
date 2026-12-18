module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# The possible labels at the modulo-nine tie

The target has label six. A term of label one through six can
therefore be tested by adjoining at most five other terms of label
one. The resulting deficit excludes labels two through six.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_nine_label {n u x : ℕ} (h9 : ¬ 9 ∣ n) (hu : n ≡ 6 * u [MOD 9])
    (hx : ¬ 9 ∣ x) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 8 ∧ x ≡ j * u [MOD 9] := by
  have hu3 : ¬ 3 ∣ u := by unfold Nat.ModEq at hu; omega
  have hc : Nat.Coprime u 9 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hu3).symm.pow_right 2
  obtain ⟨k, hk⟩ := exists_mul_modEq_of_gcd_dvd (by decide : 0 < 9)
    (show Nat.gcd u 9 ∣ x by rw [hc.gcd_eq_one]; exact one_dvd _)
  have hm := hk.symm.trans ((Nat.mod_modEq k 9).mul_right u).symm
  refine ⟨k % 9, ?_, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)), hm⟩
  by_contra! h
  rw [show k % 9 = 0 by omega, Nat.zero_mul] at hm
  exact hx (Nat.modEq_zero_iff_dvd.mp hm)

private theorem fifth_nine_sum {u : ℕ} {D : Finset ℕ}
    (hD : ∀ y ∈ D, y ≡ u [MOD 9]) : (∑ y ∈ D, y) ≡ D.card * u [MOD 9] := by
  induction D using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert y D hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul, Nat.add_comm _ u]
    exact (hD y (Finset.mem_insert_self _ _)).add
      (ih fun z hz => hD z (Finset.mem_insert_of_mem hz))

/-- Only labels zero, one, seven and eight can occur. Every
term of label one lies above the lower edge needed for counting. -/
theorem fifth_nine_classes {n N u : ℕ} {A : Finset ℕ}
    (_hd : 420 ∣ n) (h9 : ¬ 9 ∣ n) (hn : 100000000 ≤ n)
    (hN : N = 8 * (n / 42) ∨ N = 8 * (n / 42) - 1) (hu : n ≡ 6 * u [MOD 9])
    (ha : Avoids A n) (hh : 100000000 * ((multiplesInInterval N 9 \ A).card + 1) ≤ n)
    (ht : 6 ≤ (A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000).card) :
    ∀ x ∈ A ∩ Finset.Icc 1 N, 9 ∣ x ∨ (x ≡ u [MOD 9] ∧ 4 * n ≤ 25 * x) ∨
      x ≡ 7 * u [MOD 9] ∨ x ≡ 8 * u [MOD 9] := by
  let T := A.filter fun x => x ≡ u [MOD 9] ∧ x ≤ n / 6 + n / 10000
  change 6 ≤ T.card at ht
  intro x hx
  obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
  have hxN := (Finset.mem_Icc.mp hxI).2
  by_cases hx9 : 9 ∣ x
  · exact Or.inl hx9
  obtain ⟨j, hj, hj', hjx⟩ := fifth_nine_label h9 hu hx9
  apply Or.inr
  by_cases h6 : j ≤ 6
  swap
  · apply Or.inr
    rcases (show j = 7 ∨ j = 8 by omega) with rfl | rfl
    · exact Or.inl hjx
    · exact Or.inr hjx
  have hpred := Finset.pred_card_le_card_erase (s := T) (a := x)
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (show 6 - j ≤ (T.erase x).card by omega)
  have hDT := hD.trans (Finset.erase_subset _ _)
  have hnot : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hB : insert x D ⊆ A \ multiplesInInterval N 9 := by
    intro y hy
    have h : y ∈ A ∧ ¬ 9 ∣ y := by
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨hxA, hx9⟩
      · obtain ⟨hyA, hyu, _⟩ := Finset.mem_filter.mp (hDT h)
        unfold Nat.ModEq at hu hyu
        exact ⟨hyA, by omega⟩
    refine Finset.mem_sdiff.mpr ⟨h.1, fun hm => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact h.2 (dvd_mul_right _ _)
  have hmod : (∑ b ∈ insert x D, b) ≡ n [MOD 9] := by
    rw [Finset.sum_insert hnot]
    apply (hjx.add (fifth_nine_sum (D := D) (fun b hb => (Finset.mem_filter.mp (hDT hb)).2.1))).trans
    rw [← Nat.add_mul, show j + D.card = 6 by omega]
    exact hu.symm
  have hgap : n < x + (∑ b ∈ D, b) + n / 1000 := by
    by_contra! h
    have hle : (∑ b ∈ insert x D, b) + n / 1000 ≤ n := by rwa [Finset.sum_insert hnot]
    have hsum := (Nat.le_add_right _ _).trans hle
    apply forbid_deficit_of_multiples (k := 8) (by decide) ha hB
      ((Nat.modEq_iff_dvd' hsum).mp hmod) _ _ hsum
    · apply le_trans _ (Nat.le_sub_of_add_le' hle)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
      linarith only [hh, Nat.zero_le (multiplesInInterval N 9 \ A).card]
    · clear * - hn hN
      omega
  have hsum : ∑ b ∈ D, b ≤ D.card * (n / 6 + n / 10000) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul D (fun b => b)
      (n / 6 + n / 10000) (fun _ hb => (Finset.mem_filter.mp (hDT hb)).2.2)
  have h1 : j = 1 := by
    by_contra hne
    have := hsum.trans (Nat.mul_le_mul_right _ (show D.card ≤ 4 by omega))
    omega
  rw [h1, one_mul] at hjx
  have := hsum.trans (Nat.mul_le_mul_right _ (show D.card ≤ 5 by omega))
  exact Or.inl ⟨hjx, by omega⟩

end Erdos361.Reciprocal
