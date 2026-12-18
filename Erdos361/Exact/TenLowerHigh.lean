module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose

/-!
# Seven bands at the complementary cutoff 7/10

The three original bands, two bands up to the midpoint and the
reflections of the missing sites give seven disjoint intervals.
Label j lies between 10jt and 11jt. A sum of 110t would require
all its terms to be endpoints on the same side.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def tenHighBands (t a N : ℕ) : Finset ℕ :=
  Finset.Icc (10 * t) a ∪ Finset.Icc (20 * t) (22 * t) ∪
    Finset.Icc (30 * t + 1) (33 * t - 1) ∪ Finset.Icc (40 * t + 1) (44 * t - 1) ∪
    Finset.Icc (50 * t + 1) (55 * t) ∪ Finset.Icc (60 * t) (66 * t) ∪ Finset.Icc (70 * t) N

/-- Only labels 1, 2, 6 and 7 can attain their lower endpoints.
The upper endpoints of bands 1 and 7 depend on the cutoff. -/
private theorem ten_high_label {t a N x : ℕ} (ht : 0 < t) (ha : a ≤ 11 * t)
    (hN : N ≤ 77 * t) (hx : x ∈ tenHighBands t a N) :
    ∃ j : ℕ, j * (10 * t) ≤ x ∧ x ≤ j * (11 * t) ∧
      (x = j * (10 * t) → x = 10 * t ∨ x = 20 * t ∨ x = 60 * t ∨ x = 70 * t) ∧
      (x = j * (11 * t) → (x = 11 * t ∧ a = 11 * t) ∨ x = 22 * t ∨
        x = 55 * t ∨ x = 66 * t ∨ (x = 77 * t ∧ N = 77 * t)) := by
  simp only [tenHighBands, Finset.mem_union, Finset.mem_Icc] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h) | h
  · exact ⟨1, by omega⟩
  · exact ⟨2, by omega⟩
  · exact ⟨3, by omega⟩
  · exact ⟨4, by omega⟩
  · exact ⟨5, by omega⟩
  · exact ⟨6, by omega⟩
  · exact ⟨7, by omega⟩

private theorem ten_lower_endpoints {t : ℕ} {B : Finset ℕ} (ht : 0 < t)
    (hB : ∀ x ∈ B, x = 10 * t ∨ x = 20 * t ∨ x = 60 * t ∨ x = 70 * t)
    (hs : ∑ x ∈ B, x = 110 * t) : False := by
  have hterm (x : ℕ) (hx : x ∈ B) :
      x = (if x = 10 * t then 10 * t else 0) + (if x = 20 * t then 20 * t else 0) +
        (if x = 60 * t then 60 * t else 0) + (if x = 70 * t then 70 * t else 0) := by
    have := hB x hx
    grind only
  have h := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hs] at h
  split_ifs at h <;> omega

private theorem ten_upper_endpoints {t a N : ℕ} {B : Finset ℕ} (ht : 0 < t)
    (hedge : a < 11 * t ∨ N < 77 * t)
    (hB : ∀ x ∈ B, (x = 11 * t ∧ a = 11 * t) ∨ x = 22 * t ∨ x = 55 * t ∨
      x = 66 * t ∨ (x = 77 * t ∧ N = 77 * t))
    (hs : ∑ x ∈ B, x = 110 * t) : False := by
  have hbad : 11 * t ∉ B ∨ 77 * t ∉ B := by
    by_contra! h
    have := hB _ h.1
    have := hB _ h.2
    omega
  have hterm (x : ℕ) (hx : x ∈ B) :
      x = (if x = 11 * t then 11 * t else 0) + (if x = 22 * t then 22 * t else 0) +
        (if x = 55 * t then 55 * t else 0) + (if x = 66 * t then 66 * t else 0) +
        (if x = 77 * t then 77 * t else 0) := by
    have := hB x hx
    grind (splits := 12) only
  have h := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hs] at h
  rcases hbad with hbad | hbad <;> rw [ite_eq_right hbad] at h <;> split_ifs at h <;> omega

private theorem ten_high_avoids {t a N : ℕ} (ht : 0 < t) (ha : a ≤ 11 * t)
    (hN : N ≤ 77 * t) (hedge : a < 11 * t ∨ N < 77 * t) :
    Avoids (tenHighBands t a N) (110 * t) := by
  intro B hB hs
  choose! j hj using fun x (hx : x ∈ B) =>
    ten_high_label ht ha hN (Finset.mem_powerset.mp hB hx)
  by_cases h : ∑ x ∈ B, j x ≤ 10
  · apply ten_upper_endpoints ht hedge _ hs
    intro x hx
    apply (hj x hx).2.2.2
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun y hy => (hj y hy).2.1)
      ⟨x, hx, lt_of_le_of_ne (hj x hx).2.1 hne⟩
    rw [hs, ← Finset.sum_mul] at hlt
    have := Nat.mul_le_mul_right (11 * t) h
    omega
  apply ten_lower_endpoints ht _ hs
  intro x hx
  apply (hj x hx).2.2.1
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun y hy => (hj y hy).1)
    ⟨x, hx, lt_of_le_of_ne (hj x hx).1 (Ne.symm hne)⟩
  rw [hs, ← Finset.sum_mul] at hlt
  have := Nat.mul_le_mul_right (10 * t) (lt_of_not_ge h)
  omega

/-- Append one band above the current endpoint. -/
private theorem ten_high_append {B : Finset ℕ} {a b c : ℕ} (hB : B ⊆ Finset.Icc 1 a)
    (hab : a < b) (hbc : b ≤ c) :
    B ∪ Finset.Icc b c ⊆ Finset.Icc 1 c ∧ (B ∪ Finset.Icc b c).card = B.card + (c + 1 - b) := by
  constructor
  · intro x hx
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hB h)
      omega
    · have := Finset.mem_Icc.mp h
      omega
  · have hd : Disjoint B (Finset.Icc b c) :=
      Finset.disjoint_left.mpr fun _ hx hy =>
        (hab.trans_le (Finset.mem_Icc.mp hy).1).not_ge (Finset.mem_Icc.mp (hB hx)).2
    rw [Finset.card_union_of_disjoint hd, Nat.card_Icc]

private theorem ten_high_count {t a N M : ℕ} (ht : 0 < t) (ha : 10 * t ≤ a)
    (ha' : a ≤ 11 * t) (hN : 70 * t ≤ N) (hN' : N ≤ 77 * t) (hM : N ≤ M)
    (hedge : a < 11 * t ∨ N < 77 * t) :
    a + N + 2 - 60 * t ≤ intervalMaximumSize M (110 * t) := by
  have h₁ : Finset.Icc (10 * t) a ⊆ Finset.Icc 1 a := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  obtain ⟨h₂, hc₂⟩ := ten_high_append h₁ (b := 20 * t) (c := 22 * t) (by omega) (by omega)
  obtain ⟨h₃, hc₃⟩ := ten_high_append h₂ (b := 30 * t + 1) (c := 33 * t - 1) (by omega) (by omega)
  obtain ⟨h₄, hc₄⟩ := ten_high_append h₃ (b := 40 * t + 1) (c := 44 * t - 1) (by omega) (by omega)
  obtain ⟨h₅, hc₅⟩ := ten_high_append h₄ (b := 50 * t + 1) (c := 55 * t) (by omega) (by omega)
  obtain ⟨h₆, hc₆⟩ := ten_high_append h₅ (b := 60 * t) (c := 66 * t) (by omega) (by omega)
  obtain ⟨h₇, hc₇⟩ := ten_high_append h₆ (by omega) hN
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hM⟩
  have h := le_intervalMaximumSize (h₇.trans hsub) (ten_high_avoids ht ha' hN' hedge)
  rw [hc₇, hc₆, hc₅, hc₄, hc₃, hc₂, Nat.card_Icc] at h
  omega

/-- Once the last band reaches 7n/10, omit the upper endpoint of
the first band. At smaller cutoffs the first band can be full. -/
theorem ten_high_lower_near {n M : ℕ} (hd : 110 ∣ n) (hn : 110 ≤ n) (hM : 7 * n / 11 ≤ M) :
    min (14 * n / 55 + 1) (M + 2 - 49 * n / 110) ≤ intervalMaximumSize M n := by
  obtain ⟨t, rfl⟩ := hd
  have ht : 0 < t := by omega
  by_cases h : 77 * t ≤ M
  · have := ten_high_count (a := 11 * t - 1) ht (by omega) (by omega) (by omega) le_rfl h
      (Or.inl (by omega))
    omega
  have := ten_high_count (a := 11 * t) (N := M) ht (by omega) le_rfl (by omega) (by omega)
    le_rfl (Or.inr (by omega))
  omega

/-- The seven bands attain the complementary lower bound. -/
theorem ten_high_lower {n : ℕ} (hd : 110 ∣ n) (hn : 110 ≤ n) :
    14 * n / 55 + 1 ≤ intervalMaximumSize (7 * n / 10) n := by
  have := ten_high_lower_near (M := 7 * n / 10) hd hn (by omega)
  omega

end Erdos361.Reciprocal
