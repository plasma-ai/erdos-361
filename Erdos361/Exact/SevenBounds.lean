module

public import Erdos361.Exact.SevenNear
import Erdos361.Exact.SevenLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forcing the second progression modulo seven

A sum of three prefix terms still leaves a linear deficit. This
restricts the labels occurring at least twice to a single class.
Six representatives near n / 6 then force every nonmultiple to have
label one and lie close enough to the threshold for the finite counts.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- For a term of label j, take 6 - j other terms of label one. -/
private theorem seven_residue {C : Finset ℕ} {n N : ℕ}
    (h7 : ¬ 7 ∣ n) (hhi : 100 * N ≤ 32 * n) (hn : 1000000 ≤ n)
    (hC : C ⊆ Finset.Icc 1 N) (hdiv : ∀ x ∈ C, ¬ 7 ∣ x)
    (hnear : 6 ≤ ((C.filter fun x => 7 ∣ x + n).filter (· ≤ n / 6 + 126)).card)
    (hhit : ∀ B ⊆ C, 1000 * (∑ b ∈ B, b) ≤ 999 * n → ¬ 7 ∣ (∑ b ∈ B, b) + 6 * n) :
    ∀ x ∈ C, 7 ∣ x + n ∧ 4 * n ≤ 25 * x := by
  let T := (C.filter fun x => 7 ∣ x + n).filter (· ≤ n / 6 + 126)
  intro x hx
  obtain ⟨m, hm, hx7⟩ : ∃ m : ℕ, m ≤ 5 ∧ 7 ∣ x + (6 - m) * n := by
    rcases seven_label h7 (hdiv x hx) with h | h | h | h | h | h
    · exact ⟨5, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨0, by decide, h⟩
  change 6 ≤ T.card at hnear
  have hpred := Finset.pred_card_le_card_erase (s := T) (a := x)
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ (T.erase x).card by omega)
  have hDT := hD.trans (Finset.erase_subset _ _)
  have hnot : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hsub := hDT.trans (Finset.filter_subset _ _)
  have hB := Finset.insert_subset hx (hsub.trans (Finset.filter_subset _ _))
  have hsum : ∑ b ∈ D, b ≤ m * (n / 6 + 126) := by
    simpa only [smul_eq_mul, hcard] using Finset.sum_le_card_nsmul D (fun b => b)
      (n / 6 + 126) (fun _ hb => (Finset.mem_filter.mp (hDT hb)).2)
  have hs : 7 ∣ ∑ b ∈ D, (b + n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hsub hb)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard] at hs
  have hgap : 999 * n < 1000 * (x + ∑ b ∈ D, b) := by
    by_contra! h
    apply hhit (insert x D) hB (by rwa [Finset.sum_insert hnot])
    have hmul : (6 - m) * n + m * n = 6 * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_insert hnot, ← hmul, add_add_add_comm]
    exact dvd_add hx7 hs
  have he : m = 5 := by
    by_contra hne
    have := Nat.mul_le_mul_right (n / 6 + 126) (show m ≤ 4 by omega)
    have := (Finset.mem_Icc.mp (hC hx)).2
    omega
  rw [he] at hsum hx7
  exact ⟨by simpa using hx7, by omega⟩

/-- The only information about the model needed for a competitive
prefix is the number of missing multiples. -/
theorem third_join_seven_bounds {A : Finset ℕ} {n N : ℕ}
    (h7 : ¬ 7 ∣ n) (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 32 * n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hsize : N / 7 + ((N + n) / 7 - n / 6) ≤ A.card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x) := by
  let C := A \ multiplesInInterval N 7
  have hn : 1000000 ≤ n := by omega
  have hC : C ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hA
  have hdiv (x : ℕ) (hx : x ∈ C) : ¬ 7 ∣ x := by
    intro h
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp (hC hx)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨x / 7, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hpos h) (by decide), Nat.div_le_div_right hle⟩,
      Nat.mul_div_cancel' h⟩)
  have hcount : (N + n) / 7 - n / 6 ≤ C.card := by
    have h : A.card ≤ C.card + (multiplesInInterval N 7).card :=
      Finset.card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N (by decide)] at h
    omega
  have hhit (B : Finset ℕ) (hB : B ⊆ C) := seven_forbid hlo ha hholes hB
  obtain ⟨j, hj, hmajor⟩ := seven_labels h7 hdiv (by
    intro B hB hcard
    have hsum : ∑ b ∈ B, b ≤ 3 * N := by
      apply le_trans _ (Nat.mul_le_mul_right N hcard)
      simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) N
        (fun _ hb => (Finset.mem_Icc.mp (hC (hB hb))).2)
    exact hhit B hB (by omega))
  have hnear := seven_near j hlo (by omega) hC hcount hmajor
  have h1 := seven_major_one (by omega) hj hnear hhit
  simp only [h1, one_mul] at hnear
  intro x hx
  by_cases hd : 7 ∣ x
  · exact Or.inl hd
  apply Or.inr
  apply seven_residue h7 hhi hn hC hdiv hnear hhit x
  refine Finset.mem_sdiff.mpr ⟨hx, fun h => ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact hd (dvd_mul_right _ _)

/-- Restrict the label bound to the window about three tenths. -/
theorem seven_bounds {A : Finset ℕ} {n N : ℕ}
    (h7 : ¬ 7 ∣ n) (hlo : 20 * n ≤ 100 * N) (hhi : 100 * N ≤ 31 * n)
    (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hsize : N / 7 + ((N + n) / 7 - n / 6) ≤ A.card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    ∀ x ∈ A, 7 ∣ x ∨ (7 ∣ x + n ∧ 4 * n ≤ 25 * x) := by
  exact third_join_seven_bounds h7 hlo (by omega) hA ha hsize hholes

end Erdos361.Reciprocal
