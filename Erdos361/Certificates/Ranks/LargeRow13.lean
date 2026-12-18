module

public import Erdos361.Certificates.Ranks.Sound
import Erdos361.Certificates.Ranks.Tail
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The row 13 rank bound for odd quotient orders at least 71

Ranks above an initial segment are paired to the common sum `⌈4e/7⌉`. In the
initial segment, ranks reaching the thresholds `e/7`, `2e/11`, and `2e/9`
receive successively higher charges. Counting these ranks gives an affine bound
with the same constant as the step integral at `2/9`.
-/

@[expose] public section

namespace Erdos361.Certificates.Ranks

private theorem quotient_ge_seven {e d : ℕ} (hodd : e % 2 = 1) (hd : d ∣ e)
    (hd' : ¬d ∣ 30) : 7 ≤ d := by
  have := odd_quotient hodd hd
  by_contra! h
  have h' : d = 1 ∨ d = 3 ∨ d = 5 := by omega
  rcases h' with rfl | rfl | rfl <;> exact hd' (by decide)

private theorem pair_reaches {e j k : ℕ} (he : 71 ≤ e) (hodd : e % 2 = 1)
    (hj : 4 * e ≤ 7 * (j + k)) :
    ∀ d, d ∣ e → ¬d ∣ 30 → threshold e d ≤ projection e d j + projection e d k := by
  intro d hd hd'
  have he' : 0 < e := by omega
  by_cases h : d = e
  · subst d
    rw [threshold_eq, ite_eq_left rfl]
    change (e + 1) / 2 ≤ j * e / e + k * e / e
    rw [Nat.mul_div_cancel _ he', Nat.mul_div_cancel _ he']
    omega
  · have hsum := projection_add_le (d := d) (j := j) (k := k) he'
    have hproj := projection_ge (d := d) (p := 4) (q := 7) he' (by decide) hj
    have hmin := quotient_ge_seven hodd hd hd'
    have hodd' := odd_quotient hodd hd
    rw [threshold_eq, ite_eq_right h]
    omega

private theorem single_reaches {e j : ℕ} (he : 71 ≤ e) (hodd : e % 2 = 1) :
    (e ≤ 7 * j → ∀ d, d ∣ e → ¬d ∣ 30 → threshold e d ≤ 6 * projection e d j) ∧
    (2 * e ≤ 11 * j → ∀ d, d ∣ e → ¬d ∣ 30 → threshold e d ≤ 4 * projection e d j) ∧
    (2 * e ≤ 9 * j → ∀ d, d ∣ e → ¬d ∣ 30 → threshold e d ≤ 3 * projection e d j) := by
  have he' : 0 < e := by omega
  have floorBounds (d : ℕ) (hd : d ∣ e) (hd' : ¬d ∣ 30) :
      (d - 1) / 2 ≤ 6 * (d / 7) ∧ (d - 1) / 2 ≤ 4 * (2 * d / 11) ∧
        (d - 1) / 2 ≤ 3 * (2 * d / 9) := by
    have hmin := quotient_ge_seven hodd hd hd'
    by_cases hlarge : 17 ≤ d
    · refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hsmall : d ≤ 16 := by omega
      interval_cases d <;> decide
  have self (j : ℕ) : projection e e j = j := Nat.mul_div_cancel _ he'
  refine ⟨?_, ?_, ?_⟩
  · intro hj d hd hd'
    by_cases hd'': d = e
    · subst d
      rw [threshold_eq, ite_eq_left rfl, self]
      omega
    · rw [threshold_eq, ite_eq_right hd'']
      exact (floorBounds d hd hd').1.trans (Nat.mul_le_mul_left 6
        (by simpa only [one_mul] using
          (projection_ge (j := j) (d := d) (p := 1) (q := 7) he' (by decide) (by omega))))
  · intro hj d hd hd'
    by_cases hd'': d = e
    · subst d
      rw [threshold_eq, ite_eq_left rfl, self]
      omega
    · rw [threshold_eq, ite_eq_right hd'']
      exact (floorBounds d hd hd').2.1.trans (Nat.mul_le_mul_left 4
        (projection_ge (p := 2) (q := 11) he' (by decide) hj))
  · intro hj d hd hd'
    by_cases hd'': d = e
    · subst d
      rw [threshold_eq, ite_eq_left rfl, self]
      omega
    · rw [threshold_eq, ite_eq_right hd'']
      exact (floorBounds d hd hd').2.2.trans (Nat.mul_le_mul_left 3
        (projection_ge (p := 2) (q := 9) he' (by decide) hj))

private theorem step_le {e m j : ℕ} {c L : ℝ} {z : ℕ → ℝ} (he : 71 ≤ e)
    (hodd : e % 2 = 1) (hc : 0 ≤ c) (hL : 17 * c / 12 ≤ L)
    (hz : RankCosts 30 e m L z) (hj : 1 ≤ j) (hjm : j ≤ m) :
    ((if e ≤ 7 * j then 17 * c / 72 else 0) +
      (if 2 * e ≤ 11 * j then 17 * c / 144 else 0) +
      (if 2 * e ≤ 9 * j then c / 16 else 0)) ≤ z j := by
  have ⟨h6, h4, h3⟩ := single_reaches (j := j) he hodd
  by_cases h9 : 2 * e ≤ 9 * j
  · have h := hz.single j hj hjm 3 (by decide) (h3 h9)
    rw [ite_eq_left (show e ≤ 7 * j by omega), ite_eq_left (show 2 * e ≤ 11 * j by omega),
      ite_eq_left h9]
    norm_num at h
    linarith
  by_cases h11 : 2 * e ≤ 11 * j
  · have h := hz.single j hj hjm 4 (by decide) (h4 h11)
    rw [ite_eq_left (show e ≤ 7 * j by omega), ite_eq_left h11, ite_eq_right h9]
    norm_num at h
    linarith
  by_cases h7 : e ≤ 7 * j
  · have h := hz.single j hj hjm 6 (by decide) (h6 h7)
    rw [ite_eq_left h7, ite_eq_right h11, ite_eq_right h9]
    norm_num at h
    linarith
  · simpa [h7, h11, h9] using hz.nonneg j

/-- For odd `e ≥ 71`, the rank costs, including one zero residue of width `c`,
give the row 13 cap `98341 / 393624` times `e * c`. -/
theorem row13_large_bound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ} (he : 71 ≤ e)
    (hodd : e % 2 = 1) (hm : m ≤ (e - 1) / 2) (hc : 0 ≤ c) (hL : 17 * c / 12 ≤ L)
    (hz : RankCosts 30 e m L z) :
    (m + 1 : ℝ) * c - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (98341 / 393624) * c := by
  let D := (4 * e + 6) / 7
  let u := min m (D - m - 1)
  have hu : u ≤ m := Nat.min_le_left _ _
  have huD : u ≤ D - m - 1 := Nat.min_le_right _ _
  have hmD : m < D := by omega
  have hunpaired := Finset.sum_le_sum (s := Finset.Icc 1 u) (fun j hj =>
    let ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    step_le he hodd hc hL hz hj₁ (hj₂.trans hu))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hunpaired
  have h1 := sum_step_ge (u := u) (p := e) (q := 7) (first := (e + 6) / 7)
    (t := (e : ℝ) / 7) (a := 17 * c / 72) (by positivity) (by omega) (by omega) (by
      have h : 7 * ((e + 6) / 7) ≤ e + 6 := by omega
      have h' : 7 * (↑((e + 6) / 7 : ℕ) : ℝ) ≤ (e : ℝ) + 6 := by exact_mod_cast h
      linarith)
  have h2 := sum_step_ge (u := u) (p := 2 * e) (q := 11) (first := (2 * e + 10) / 11)
    (t := 2 * (e : ℝ) / 11) (a := 17 * c / 144) (by positivity) (by omega) (by omega) (by
      have h : 11 * ((2 * e + 10) / 11) ≤ 2 * e + 10 := by omega
      have h' : 11 * (↑((2 * e + 10) / 11 : ℕ) : ℝ) ≤ 2 * (e : ℝ) + 10 := by exact_mod_cast h
      linarith)
  have h3 := sum_step_ge (u := u) (p := 2 * e) (q := 9) (first := (2 * e + 8) / 9)
    (t := 2 * (e : ℝ) / 9) (a := c / 16) (by positivity) (by omega) (by omega) (by
      have h : 9 * ((2 * e + 8) / 9) ≤ 2 * e + 8 := by omega
      have h' : 9 * (↑((2 * e + 8) / 9 : ℕ) : ℝ) ≤ 2 * (e : ℝ) + 8 := by exact_mod_cast h
      linarith)
  have hsize : 0 ≤ (m : ℝ) - u := sub_nonneg.mpr (Nat.cast_le.mpr hu)
  have hpaired : ((m : ℝ) - u) * (17 * c / 12) ≤ 2 * ∑ j ∈ Finset.Ioc u m, z j := by
    by_cases h : u = m
    · simp [h]
    · have hD : D = m + u + 1 := by omega
      refine (mul_le_mul_of_nonneg_left hL hsize).trans (pair_interval_charge hu hD ?_)
      intro j hj
      have ⟨hj₁, hj₂⟩ := Finset.mem_Ioc.mp hj
      have hreach := pair_reaches (j := j) (k := D - j) he hodd (by omega)
      exact hz.pair j (D - j) (by omega) hj₂ (by omega) (by omega) hreach
  have hlimit : (m : ℝ) - u ≤ 4 * (e : ℝ) / 7 - 2 * (u : ℝ) := by
    have h : 7 * (m + u) ≤ 4 * e := by omega
    have h' : 7 * ((m : ℝ) + u) ≤ 4 * (e : ℝ) := by exact_mod_cast h
    linarith
  have hlimit' := mul_le_mul_of_nonneg_right hlimit (show 0 ≤ 7 * c / 24 by positivity)
  have heR : (71 : ℝ) ≤ e := by exact_mod_cast he
  have hc0 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ e / 71 by linarith) hc
  have hs : Finset.Ico (u + 1) (m + 1) = Finset.Ioc u m := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_consecutive z (n := u + 1) (by omega) (by omega),
    Finset.Ico_add_one_right_eq_Icc, hs]
  nlinarith only [h1, h2, h3, hunpaired, hpaired, hlimit', hc0]

end Erdos361.Certificates.Ranks
