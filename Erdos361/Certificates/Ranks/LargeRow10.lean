module

public import Erdos361.Certificates.Ranks.Tail
import Erdos361.Certificates.Ranks.Row10
import Erdos361.Certificates.RankTail.Cover
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The row 10 rank bound beyond the finite table -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

private theorem quotient_ge_five {e d : ℕ} (hodd : e % 2 = 1) (hd : d ∣ e)
    (hd' : ¬ d ∣ 6) : 5 ≤ d := by
  have := odd_quotient hodd hd
  by_contra! h
  have h' : d = 1 ∨ d = 3 := by omega
  rcases h' with rfl | rfl <;> exact hd' (by decide)

private theorem pair_reaches {e j k : ℕ} (he : 251 ≤ e) (hodd : e % 2 = 1)
    (hj : 3 * e ≤ 5 * (j + k)) :
    ∀ d, d ∣ e → ¬ d ∣ 6 → threshold e d ≤ projection e d j + projection e d k := by
  intro d hd hd'
  have he' : 0 < e := by omega
  by_cases h : d = e
  · subst d
    rw [threshold_eq, ite_eq_left rfl]
    change (e + 1) / 2 ≤ j * e / e + k * e / e
    rw [Nat.mul_div_cancel _ he', Nat.mul_div_cancel _ he']
    omega
  · have := projection_add_le (d := d) (j := j) (k := k) he'
    have := projection_ge (d := d) (p := 3) (q := 5) he' (by decide) hj
    have := quotient_ge_five hodd hd hd'
    have := odd_quotient hodd hd
    rw [threshold_eq, ite_eq_right h]
    omega

private theorem single_reaches {e j : ℕ} (he : 251 ≤ e) (hodd : e % 2 = 1) :
    (e ≤ 5 * j → ∀ d, d ∣ e → ¬ d ∣ 6 → threshold e d ≤ 4 * projection e d j) ∧
    (e ≤ 4 * j → ∀ d, d ∣ e → ¬ d ∣ 6 → threshold e d ≤ 3 * projection e d j) := by
  have he' : 0 < e := by omega
  have floorBounds (d : ℕ) (hd : d ∣ e) (hd' : ¬ d ∣ 6) :
      (d - 1) / 2 ≤ 4 * (d / 5) ∧ (d - 1) / 2 ≤ 3 * (d / 4) := by
    have := quotient_ge_five hodd hd hd'
    have := odd_quotient hodd hd
    by_cases h : 13 ≤ d
    · constructor <;> omega
    · have hd'' : d ≤ 12 := by omega
      interval_cases d <;> decide
  have self (j : ℕ) : projection e e j = j := Nat.mul_div_cancel _ he'
  constructor
  · intro hj d hd hd'
    by_cases h : d = e
    · subst d; rw [threshold_eq, ite_eq_left rfl, self]; omega
    · rw [threshold_eq, ite_eq_right h]
      exact (floorBounds d hd hd').1.trans (Nat.mul_le_mul_left 4
        (by simpa only [one_mul] using (projection_ge (j := j) (d := d) (p := 1) (q := 5)
          he' (by decide) (by omega))))
  · intro hj d hd hd'
    by_cases h : d = e
    · subst d; rw [threshold_eq, ite_eq_left rfl, self]; omega
    · rw [threshold_eq, ite_eq_right h]
      exact (floorBounds d hd hd').2.trans (Nat.mul_le_mul_left 3
        (by simpa only [one_mul] using (projection_ge (j := j) (d := d) (p := 1) (q := 4)
          he' (by decide) (by omega))))

private theorem step_le {e m j : ℕ} {L : ℝ} {z : ℕ → ℝ} (he : 251 ≤ e)
    (hodd : e % 2 = 1) (hL : 29 / 50 ≤ L) (hz : RankCosts 6 e m L z)
    (hj : 1 ≤ j) (hjm : j ≤ m) :
    ((if e ≤ 5 * j then 29 / 200 else 0) + (if e ≤ 4 * j then 29 / 600 else 0)) ≤ z j := by
  have ⟨h4, h3⟩ := single_reaches (j := j) he hodd
  by_cases h : e ≤ 4 * j
  · have hs := hz.single j hj hjm 3 (by decide) (h3 h)
    rw [ite_eq_left (show e ≤ 5 * j by omega), ite_eq_left h]
    norm_num at hs
    linarith
  by_cases h' : e ≤ 5 * j
  · have hs := hz.single j hj hjm 4 (by decide) (h4 h')
    rw [ite_eq_left h', ite_eq_right h]
    norm_num at hs
    linarith
  · simpa [h, h'] using hz.nonneg j

private theorem sum_step_max {u p q first : ℕ} {t b : ℝ} (hb : 0 ≤ b)
    (hfirst : 1 ≤ first) (hreach : p ≤ q * first) (ht : (first : ℝ) - 1 ≤ t) :
    b * max 0 ((u : ℝ) - t) ≤ ∑ j ∈ Finset.Icc 1 u, if p ≤ q * j then b else 0 := by
  rw [mul_max_of_nonneg _ _ hb, mul_zero]
  apply max_le (Finset.sum_nonneg fun _ _ => by split <;> positivity)
  rw [mul_comm]
  exact sum_step_ge hb hfirst hreach ht

/-- For odd orders at least 251, the paired ranks and two unpaired rank steps give the
row 10 ramp across the upper cutoff band. -/
theorem row10_large_bound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ} (he : 251 ≤ e)
    (hodd : e % 2 = 1) (hm : m ≤ (e - 1) / 2) (hlo : 9 / 22 ≤ c)
    (hhi : c ≤ 17 / 36) (hL : 29 / 50 ≤ L) (hz : RankCosts 6 e m L z) :
    (m + 1 : ℝ) * c - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (2 * c - 1 / 4) / 5 := by
  let D := (3 * e + 4) / 5
  let u := min m (D - m - 1)
  have hu : u ≤ m := Nat.min_le_left _ _
  have huD : u ≤ D - m - 1 := Nat.min_le_right _ _
  have hmD : m < D := by omega
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 u) (fun j hj =>
    let ⟨hj₀, hj₁⟩ := Finset.mem_Icc.mp hj
    step_le he hodd hL hz hj₀ (hj₁.trans hu))
  rw [Finset.sum_add_distrib] at hsum
  have hs₁ := sum_step_max (u := u) (p := e) (q := 5) (first := (e + 4) / 5)
    (t := (e : ℝ) / 5) (b := 29 / 200) (by norm_num) (by omega) (by omega) (by
      have h := Nat.div_mul_le_self (e + 4) 5
      have h' : (↑((e + 4) / 5 : ℕ) : ℝ) * 5 ≤ (e : ℝ) + 4 := by exact_mod_cast h
      linarith)
  have hs₂ := sum_step_max (u := u) (p := e) (q := 4) (first := (e + 3) / 4)
    (t := (e : ℝ) / 4) (b := 29 / 600) (by norm_num) (by omega) (by omega) (by
      have h := Nat.div_mul_le_self (e + 3) 4
      have h' : (↑((e + 3) / 4 : ℕ) : ℝ) * 4 ≤ (e : ℝ) + 3 := by exact_mod_cast h
      linarith)
  have hpaired : ((m : ℝ) - u) * (29 / 50) ≤ 2 * ∑ j ∈ Finset.Ioc u m, z j := by
    by_cases h : u = m
    · simp [h]
    · have hD : D = m + u + 1 := by omega
      refine (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr (Nat.cast_le.mpr hu))).trans
        (pair_interval_charge hu hD ?_)
      intro j hj
      have ⟨hj₁, hj₂⟩ := Finset.mem_Ioc.mp hj
      exact hz.pair j (D - j) (by omega) hj₂ (by omega) (by omega)
        (pair_reaches he hodd (by omega))
  have hlimit : (m : ℝ) - u ≤ 3 * (e : ℝ) / 5 - 2 * (u : ℝ) := by
    have h : 5 * (m + u) ≤ 3 * e := by omega
    have h' : 5 * ((m : ℝ) + u) ≤ 3 * (e : ℝ) := by exact_mod_cast h
    linarith
  have hlimit' := mul_le_mul_of_nonneg_right hlimit (show 0 ≤ c - 29 / 100 by linarith)
  have heR : (251 : ℝ) ≤ e := by exact_mod_cast he
  have hepos : (0 : ℝ) < e := by linarith
  have hc0 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ e / 251 by linarith) (show 0 ≤ c by linarith)
  have hscale (q : ℝ) : max 0 ((u : ℝ) / e - q) * e = max 0 ((u : ℝ) - q * e) := by
    rw [max_mul_of_nonneg _ _ hepos.le, zero_mul, sub_mul, div_mul_cancel₀ _ hepos.ne']
  have henv := mul_le_mul_of_nonneg_right
    (RankTail.envelope_le (t := (u : ℝ) / e) hlo hhi) hepos.le
  have hscaled : RankTail.envelope c ((u : ℝ) / e) * e =
      c * e / 251 + c * u - (29 / 200) * max 0 ((u : ℝ) - e / 5) -
        (29 / 600) * max 0 ((u : ℝ) - e / 4) + (3 * e / 5 - 2 * u) * (c - 29 / 100) := by
    unfold RankTail.envelope
    rw [show (e : ℝ) / 5 = (1 / 5) * e by ring, show (e : ℝ) / 4 = (1 / 4) * e by ring,
      ← hscale (1 / 5), ← hscale (1 / 4)]
    field_simp
  rw [hscaled] at henv
  have hs : Finset.Ico (u + 1) (m + 1) = Finset.Ioc u m := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_consecutive z (n := u + 1) (by omega) (by omega),
    Finset.Ico_add_one_right_eq_Icc, hs]
  nlinarith only [hs₁, hs₂, hsum, hpaired, hlimit', hc0, henv]

/-- Combining the finite table and analytic tail gives the row 10 rank bound for every
admissible odd order at least seven. -/
theorem row10_rank_bound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ} (he : 7 ≤ e)
    (hodd : e % 2 = 1) (hm : m ≤ (e - 1) / 2) (hlo : 9 / 22 ≤ c)
    (hhi : c ≤ 17 / 36) (hL : 29 / 50 ≤ L) (hz : RankCosts 6 e m L z) :
    (m + 1 : ℝ) * c - 2 / 25 - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (2 * c - 1 / 4) / 5 := by
  by_cases h : e ≤ 249
  · exact row10_finite_bound he h hodd hm hlo hhi hL hz
  · linarith only [row10_large_bound (by omega : 251 ≤ e) hodd hm hlo hhi hL hz]

end Erdos361.Certificates.Ranks
