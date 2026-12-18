module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

/-!
# Three bands at the cutoff 3/10

Write n = 110t. Label the three bands 1, 2 and 3 and the small
terms 0. A subset summing to n would need label sum at least 11
by its upper endpoints and at most 10 by its lower endpoints.
Distinctness limits the contribution of each exceptional endpoint.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def tenLabel (t x : ℕ) : ℕ :=
  if x < 10 * t - 1 then 0 else if x < 20 * t then 1 else if x < 30 * t then 2 else 3

private def tenBands (t e b N : ℕ) : Finset ℕ :=
  Finset.Icc 1 e ∪ Finset.Icc (10 * t - 1) (11 * t + b) ∪
    Finset.Icc (20 * t) (22 * t) ∪ Finset.Icc (30 * t) N

/-- Compare each term to its label times 10t + 1/2. The five exceptional
positions can fall short by at most 5 in total. -/
private theorem ten_label_le {t : ℕ} {B : Finset ℕ}
    (hs : ∑ x ∈ B, x = 110 * t) : ∑ x ∈ B, tenLabel t x ≤ 10 := by
  have hterm (x : ℕ) (_ : x ∈ B) :
      tenLabel t x * (20 * t + 1) ≤ 2 * x +
        (if x = 10 * t - 1 then 3 else 0) + (if x = 10 * t then 1 else 0) +
        (if x = 20 * t then 2 else 0) + (if x = 30 * t then 3 else 0) +
        (if x = 30 * t + 1 then 1 else 0) := by
    unfold tenLabel
    grind (splits := 16) only
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 2,
    Finset.sum_ite_eq', hs] at h
  have h' : (∑ x ∈ B, tenLabel t x) * (20 * t + 1) ≤
      2 * (110 * t) + 3 + 1 + 2 + 3 + 1 := by
    apply h.trans
    gcongr <;> split <;> omega
  by_contra! hh
  have := Nat.mul_le_mul_right (20 * t + 1) hh
  omega

/-- Compare to the label times 11t - 1/2. The upper endpoints and
the single low term can contribute at most 9/2 above this bound. -/
private theorem ten_base_avoids {t : ℕ} (ht : 0 < t) :
    Avoids (tenBands t 1 0 (33 * t)) (110 * t) := by
  intro B hB hs
  have hterm (x : ℕ) (hx : x ∈ B) :
      2 * x ≤ tenLabel t x * (22 * t - 1) +
        (if x = 1 then 2 else 0) + (if x = 11 * t then 1 else 0) +
        (if x = 22 * t then 2 else 0) + (if x = 33 * t then 3 else 0) +
        (if x = 33 * t - 1 then 1 else 0) := by
    have h := Finset.mem_powerset.mp hB hx
    simp only [tenBands, Finset.mem_union, Finset.mem_Icc] at h
    unfold tenLabel
    grind (splits := 16) only
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 2,
    Finset.sum_ite_eq', hs] at h
  have h' : 2 * (110 * t) ≤ 10 * (22 * t - 1) + 2 + 1 + 2 + 3 + 1 := by
    apply h.trans
    gcongr
    · exact ten_label_le hs
    all_goals split <;> omega
  omega

/-- Removing the largest term of the last band makes room for 2.
Compare each term to its label times 11t - 2/3. -/
private theorem ten_short_avoids {t N : ℕ} (ht : 0 < t) (hN : N < 33 * t) :
    Avoids (tenBands t 2 0 N) (110 * t) := by
  intro B hB hs
  have hterm (x : ℕ) (hx : x ∈ B) :
      3 * x ≤ tenLabel t x * (33 * t - 2) +
        (if x = 1 then 3 else 0) + (if x = 2 then 6 else 0) +
        (if x = 11 * t then 2 else 0) + (if x = 22 * t then 4 else 0) +
        (if x = 22 * t - 1 then 1 else 0) + (if x = 33 * t - 1 then 3 else 0) := by
    have h := Finset.mem_powerset.mp hB hx
    simp only [tenBands, Finset.mem_union, Finset.mem_Icc] at h
    unfold tenLabel
    grind (splits := 16) only
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum B (fun x => x) 3,
    Finset.sum_ite_eq', hs] at h
  have h' : 3 * (110 * t) ≤ 10 * (33 * t - 2) + 3 + 6 + 2 + 4 + 1 + 3 := by
    apply h.trans
    gcongr
    · exact ten_label_le hs
    all_goals split <;> omega
  omega

/-- Removing three terms also allows the first band to grow by one.
Compare each term to its label times 11t - 1. -/
private theorem ten_shorter_avoids {t N : ℕ} (ht : 0 < t) (hN : N + 3 ≤ 33 * t) :
    Avoids (tenBands t 2 1 N) (110 * t) := by
  intro B hB hs
  have hterm (x : ℕ) (hx : x ∈ B) :
      x ≤ tenLabel t x * (11 * t - 1) +
        (if x = 1 then 1 else 0) + (if x = 2 then 2 else 0) +
        (if x = 11 * t + 1 then 2 else 0) + (if x = 11 * t then 1 else 0) +
        (if x = 22 * t then 2 else 0) + (if x = 22 * t - 1 then 1 else 0) := by
    have h := Finset.mem_powerset.mp hB hx
    simp only [tenBands, Finset.mem_union, Finset.mem_Icc] at h
    unfold tenLabel
    grind (splits := 16) only
  have h := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', hs] at h
  have h' : 110 * t ≤ 10 * (11 * t - 1) + 1 + 2 + 2 + 1 + 2 + 1 := by
    apply h.trans
    gcongr
    · exact ten_label_le hs
    all_goals split <;> omega
  omega

/-- Count the low terms and the three disjoint bands. -/
private theorem ten_band_count {t e b N M : ℕ} (ht : 0 < t) (he : e ≤ 2)
    (hb : b ≤ 1) (hN : 30 * t ≤ N) (hM : N ≤ M) (hA : Avoids (tenBands t e b N) (110 * t)) :
    e + (t + 2 + b) + (2 * t + 1) + (N + 1 - 30 * t) ≤ intervalMaximumSize M (110 * t) := by
  have hsub : tenBands t e b N ⊆ Finset.Icc 1 M := by
    intro x hx
    simp only [tenBands, Finset.mem_union, Finset.mem_Icc] at hx ⊢
    omega
  have h₁ : Disjoint (Finset.Icc 1 e) (Finset.Icc (10 * t - 1) (11 * t + b)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_Icc] at hx hy
    omega
  have h₂ : Disjoint (Finset.Icc 1 e ∪ Finset.Icc (10 * t - 1) (11 * t + b))
      (Finset.Icc (20 * t) (22 * t)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_Icc] at hx hy
    omega
  have h₃ : Disjoint (Finset.Icc 1 e ∪ Finset.Icc (10 * t - 1) (11 * t + b) ∪
      Finset.Icc (20 * t) (22 * t)) (Finset.Icc (30 * t) N) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_union, Finset.mem_Icc] at hx hy
    omega
  have h := le_intervalMaximumSize hsub hA
  rw [tenBands, Finset.card_union_of_disjoint h₃, Finset.card_union_of_disjoint h₂,
    Finset.card_union_of_disjoint h₁] at h
  simp only [Nat.card_Icc] at h
  omega

/-- The proposed three-band count at an arbitrary integer endpoint. -/
def tenLowerValue (n M : ℕ) : ℕ :=
  let z := 3 * n / 10 - M
  if z ≤ 1 then 3 * n / 55 + 5 else if z = 2 then 3 * n / 55 + 4 else 3 * n / 55 + 7 - z

/-- For every cutoff reaching the third band one of the three
constructions gives the proposed count as a lower bound. -/
theorem ten_lower_near {n M : ℕ} (hd : 110 ∣ n) (hn : 110 ≤ n) (hM : 3 * n / 11 ≤ M) :
    tenLowerValue n M ≤ intervalMaximumSize M n := by
  obtain ⟨t, rfl⟩ := hd
  have ht : 0 < t := by omega
  simp only [tenLowerValue]
  by_cases h : 33 * t ≤ M
  · have := ten_band_count ht (by decide) (by decide) (by omega) h (ten_base_avoids ht)
    split_ifs <;> omega
  by_cases h' : M + 3 ≤ 33 * t
  · have := ten_band_count ht (by decide) (by decide) (by omega) le_rfl (ten_shorter_avoids ht h')
    split_ifs <;> omega
  have := ten_band_count ht (by decide) (by decide) (by omega) le_rfl
    (ten_short_avoids ht (lt_of_not_ge h))
  split_ifs <;> omega

/-- For multiples of 110 the three bands and the singleton attain the
lower bound at the cutoff 3/10. -/
theorem ten_lower {n : ℕ} (hd : 110 ∣ n) (hn : 110 ≤ n) :
    3 * n / 55 + 5 ≤ intervalMaximumSize (3 * n / 10) n := by
  simpa [tenLowerValue] using ten_lower_near (M := 3 * n / 10) hd hn (by omega)

end Erdos361.Reciprocal
