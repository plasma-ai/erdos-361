module

public import Erdos361.Certificates.Ranks.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The upper rank bound for odd orders at least 303

Ranks above an initial segment are paired to the common sum `⌈5e/9⌉`. In
the initial segment, ranks reaching `e/7`, `2e/11` and `2e/9` pass the hit test with six, four
and three copies, so they cost at least `L/6`, `L/4` and `L/3`, with `L ≥ 1 - s`. The resulting
envelope is piecewise bilinear in the cutoff and the unpaired share, and its corners are below
`s/4`.
-/

@[expose] public section

namespace Erdos361.Certificates.T3UpperRanks

open Ranks

private theorem quotient_ge_nine {e d : ℕ} (hodd : e % 2 = 1) (hd : d ∣ e)
    (hd' : ¬d ∣ 210) : 9 ≤ d := by
  have := odd_quotient hodd hd
  by_contra! h
  have h' : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by omega
  rcases h' with rfl | rfl | rfl | rfl <;> exact hd' (by decide)

private theorem pair_reaches {e j k : ℕ} (he : 303 ≤ e) (hodd : e % 2 = 1)
    (hj : 5 * e ≤ 9 * (j + k)) :
    ∀ d, d ∣ e → ¬d ∣ 210 → threshold e d ≤ projection e d j + projection e d k := by
  intro d hd hd'
  have he' : 0 < e := by omega
  by_cases h : d = e
  · subst d
    rw [threshold_eq, ite_eq_left rfl]
    change (e + 1) / 2 ≤ j * e / e + k * e / e
    rw [Nat.mul_div_cancel _ he', Nat.mul_div_cancel _ he']
    omega
  · have hsum := projection_add_le (d := d) (j := j) (k := k) he'
    have hproj := projection_ge (d := d) (p := 5) (q := 9) he' (by decide) hj
    have hmin := quotient_ge_nine hodd hd hd'
    have hodd' := odd_quotient hodd hd
    rw [threshold_eq, ite_eq_right h]
    omega

private theorem single_reaches {e j : ℕ} (he : 303 ≤ e) (hodd : e % 2 = 1) :
    (e ≤ 7 * j → ∀ d, d ∣ e → ¬d ∣ 210 → threshold e d ≤ 6 * projection e d j) ∧
    (2 * e ≤ 11 * j → ∀ d, d ∣ e → ¬d ∣ 210 → threshold e d ≤ 4 * projection e d j) ∧
    (2 * e ≤ 9 * j → ∀ d, d ∣ e → ¬d ∣ 210 → threshold e d ≤ 3 * projection e d j) := by
  have he' : 0 < e := by omega
  have floorBounds (d : ℕ) (hd : d ∣ e) (hd' : ¬d ∣ 210) :
      (d - 1) / 2 ≤ 6 * (d / 7) ∧ (d - 1) / 2 ≤ 4 * (2 * d / 11) ∧
        (d - 1) / 2 ≤ 3 * (2 * d / 9) := by
    have hmin := quotient_ge_nine hodd hd hd'
    by_cases hlarge : 17 ≤ d
    · refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hsmall : d ≤ 16 := by omega
      interval_cases d <;> decide
  have self (j : ℕ) : projection e e j = j := Nat.mul_div_cancel _ he'
  refine ⟨?_, ?_, ?_⟩
  · intro hj d hd hd'
    by_cases hd'' : d = e
    · subst d
      rw [threshold_eq, ite_eq_left rfl, self]
      omega
    · rw [threshold_eq, ite_eq_right hd'']
      exact (floorBounds d hd hd').1.trans (Nat.mul_le_mul_left 6
        (by simpa only [one_mul] using
          (projection_ge (j := j) (d := d) (p := 1) (q := 7) he' (by decide) (by omega))))
  · intro hj d hd hd'
    by_cases hd'' : d = e
    · subst d
      rw [threshold_eq, ite_eq_left rfl, self]
      omega
    · rw [threshold_eq, ite_eq_right hd'']
      exact (floorBounds d hd hd').2.1.trans (Nat.mul_le_mul_left 4
        (projection_ge (p := 2) (q := 11) he' (by decide) hj))
  · intro hj d hd hd'
    by_cases hd'' : d = e
    · subst d
      rw [threshold_eq, ite_eq_left rfl, self]
      omega
    · rw [threshold_eq, ite_eq_right hd'']
      exact (floorBounds d hd hd').2.2.trans (Nat.mul_le_mul_left 3
        (projection_ge (p := 2) (q := 9) he' (by decide) hj))

private theorem step_le {e m j : ℕ} {s L : ℝ} {z : ℕ → ℝ} (he : 303 ≤ e)
    (hodd : e % 2 = 1) (hL : 1 - s ≤ L) (hz : RankCosts 210 e m L z) (hj : 1 ≤ j)
    (hjm : j ≤ m) :
    ((if e ≤ 7 * j then (1 - s) / 6 else 0) + (if 2 * e ≤ 11 * j then (1 - s) / 12 else 0) +
      (if 2 * e ≤ 9 * j then (1 - s) / 12 else 0)) ≤ z j := by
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

private theorem sum_step_max {u p q first : ℕ} {t b : ℝ} (hb : 0 ≤ b)
    (hfirst : 1 ≤ first) (hreach : p ≤ q * first) (ht : (first : ℝ) - 1 ≤ t) :
    b * max 0 ((u : ℝ) - t) ≤ ∑ j ∈ Finset.Icc 1 u, if p ≤ q * j then b else 0 := by
  rw [mul_max_of_nonneg _ _ hb, mul_zero]
  apply max_le (Finset.sum_nonneg fun _ _ => by split <;> positivity)
  rw [mul_comm]
  exact sum_step_ge hb hfirst hreach ht

/-- The large-order envelope at cutoff `s` and unpaired share `t`: the zero label, the
unpaired ranks with their three steps, and the paired ranks of mean cost `(1 - s)/2`. -/
noncomputable def envelope (s t : ℝ) : ℝ :=
  s / 303 + s * t - (1 - s) / 6 * max 0 (t - 1 / 7) - (1 - s) / 12 * max 0 (t - 2 / 11) -
    (1 - s) / 12 * max 0 (t - 2 / 9) + (5 / 9 - 2 * t) * (s - (1 - s) / 2)

/-- The envelope is below `s/4` on the strip, since it is bilinear on each of the four pieces and
its corners are. -/
theorem envelope_le {s t : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 4 / 9) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 2 / 7) : envelope s t ≤ s / 4 := by
  unfold envelope
  have hs₁ := sub_nonneg.mpr hlo
  have hs₂ := sub_nonneg.mpr hhi
  by_cases h₁ : t ≤ 1 / 7
  · rw [max_eq_left (by linarith : t - 1 / 7 ≤ 0), max_eq_left (by linarith : t - 2 / 11 ≤ 0),
      max_eq_left (by linarith : t - 2 / 9 ≤ 0)]
    nlinarith only [mul_nonneg hs₁ ht0, mul_nonneg hs₂ ht0, mul_nonneg hs₁ (sub_nonneg.mpr h₁),
      mul_nonneg hs₂ (sub_nonneg.mpr h₁)]
  by_cases h₂ : t ≤ 2 / 11
  · have h₁' : 0 ≤ t - 1 / 7 := by linarith
    rw [max_eq_right h₁', max_eq_left (by linarith : t - 2 / 11 ≤ 0),
      max_eq_left (by linarith : t - 2 / 9 ≤ 0)]
    nlinarith only [mul_nonneg hs₁ h₁', mul_nonneg hs₂ h₁', mul_nonneg hs₁ (sub_nonneg.mpr h₂),
      mul_nonneg hs₂ (sub_nonneg.mpr h₂)]
  by_cases h₃ : t ≤ 2 / 9
  · have h₂' : 0 ≤ t - 2 / 11 := by linarith
    rw [max_eq_right (by linarith : 0 ≤ t - 1 / 7), max_eq_right h₂',
      max_eq_left (by linarith : t - 2 / 9 ≤ 0)]
    nlinarith only [mul_nonneg hs₁ h₂', mul_nonneg hs₂ h₂', mul_nonneg hs₁ (sub_nonneg.mpr h₃),
      mul_nonneg hs₂ (sub_nonneg.mpr h₃)]
  · have h₃' : 0 ≤ t - 2 / 9 := by linarith
    rw [max_eq_right (by linarith : 0 ≤ t - 1 / 7), max_eq_right (by linarith : 0 ≤ t - 2 / 11),
      max_eq_right h₃']
    nlinarith only [mul_nonneg hs₁ h₃', mul_nonneg hs₂ h₃', mul_nonneg hs₁ (sub_nonneg.mpr ht1),
      mul_nonneg hs₂ (sub_nonneg.mpr ht1)]

/-- For odd `e ≥ 201`, the rank costs with budget `L ≥ 1 - s`, including one zero label of
width `s`, give the quarter bound `e s/4` on the strip `[2/5, 5/12]`. -/
theorem upper_large_bound {e m : ℕ} {s L : ℝ} {z : ℕ → ℝ} (he : 303 ≤ e)
    (hodd : e % 2 = 1) (hm : m ≤ (e - 1) / 2) (hlo : 2 / 5 ≤ s) (hhi : s ≤ 4 / 9)
    (hL : 1 - s ≤ L) (hz : RankCosts 210 e m L z) :
    (m + 1 : ℝ) * s - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * s / 4 := by
  let D := (5 * e + 8) / 9
  let u := min m (D - m - 1)
  have hu : u ≤ m := Nat.min_le_left _ _
  have huD : u ≤ D - m - 1 := Nat.min_le_right _ _
  have hmD : m < D := by omega
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 u) (fun j hj =>
    let ⟨hj₀, hj₁⟩ := Finset.mem_Icc.mp hj
    step_le he hodd hL hz hj₀ (hj₁.trans hu))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hs₁ := sum_step_max (u := u) (p := e) (q := 7) (first := (e + 6) / 7)
    (t := (e : ℝ) / 7) (b := (1 - s) / 6) (by linarith) (by omega) (by omega) (by
      have h := Nat.div_mul_le_self (e + 6) 7
      have h' : (↑((e + 6) / 7 : ℕ) : ℝ) * 7 ≤ (e : ℝ) + 6 := by exact_mod_cast h
      linarith)
  have hs₂ := sum_step_max (u := u) (p := 2 * e) (q := 11) (first := (2 * e + 10) / 11)
    (t := 2 * (e : ℝ) / 11) (b := (1 - s) / 12) (by linarith) (by omega) (by omega) (by
      have h := Nat.div_mul_le_self (2 * e + 10) 11
      have h' : (↑((2 * e + 10) / 11 : ℕ) : ℝ) * 11 ≤ 2 * (e : ℝ) + 10 := by exact_mod_cast h
      linarith)
  have hs₃ := sum_step_max (u := u) (p := 2 * e) (q := 9) (first := (2 * e + 8) / 9)
    (t := 2 * (e : ℝ) / 9) (b := (1 - s) / 12) (by linarith) (by omega) (by omega) (by
      have h := Nat.div_mul_le_self (2 * e + 8) 9
      have h' : (↑((2 * e + 8) / 9 : ℕ) : ℝ) * 9 ≤ 2 * (e : ℝ) + 8 := by exact_mod_cast h
      linarith)
  have hpaired : ((m : ℝ) - u) * (1 - s) ≤ 2 * ∑ j ∈ Finset.Ioc u m, z j := by
    by_cases h : u = m
    · simp [h]
    · have hD : D = m + u + 1 := by omega
      refine (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr (Nat.cast_le.mpr hu))).trans
        (pair_interval_charge hu hD ?_)
      intro j hj
      have ⟨hj₁, hj₂⟩ := Finset.mem_Ioc.mp hj
      exact hz.pair j (D - j) (by omega) hj₂ (by omega) (by omega)
        (pair_reaches he hodd (by omega))
  have hlimit : (m : ℝ) - u ≤ 5 * (e : ℝ) / 9 - 2 * (u : ℝ) := by
    have h : 9 * (m + u) ≤ 5 * e := by omega
    have h' : 9 * ((m : ℝ) + u) ≤ 5 * (e : ℝ) := by exact_mod_cast h
    linarith
  have hlimit' := mul_le_mul_of_nonneg_right hlimit (show 0 ≤ s - (1 - s) / 2 by linarith)
  have heR : (303 : ℝ) ≤ e := by exact_mod_cast he
  have hepos : (0 : ℝ) < e := by linarith
  have hs0 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ e / 303 by linarith)
    (show 0 ≤ s by linarith)
  have hu27 : (u : ℝ) / e ≤ 2 / 7 := by
    have h : 7 * u ≤ 2 * e := by omega
    have h' : 7 * (u : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast h
    rw [div_le_iff₀ hepos]
    linarith
  have hscale (q : ℝ) : max 0 ((u : ℝ) / e - q) * e = max 0 ((u : ℝ) - q * e) := by
    rw [max_mul_of_nonneg _ _ hepos.le, zero_mul, sub_mul, div_mul_cancel₀ _ hepos.ne']
  have henv := mul_le_mul_of_nonneg_right
    (envelope_le (t := (u : ℝ) / e) hlo hhi (by positivity) hu27) hepos.le
  have hscaled : envelope s ((u : ℝ) / e) * e =
      s * e / 303 + s * u - (1 - s) / 6 * max 0 ((u : ℝ) - e / 7) -
        (1 - s) / 12 * max 0 ((u : ℝ) - 2 * e / 11) -
          (1 - s) / 12 * max 0 ((u : ℝ) - 2 * e / 9) + (5 * e / 9 - 2 * u) * (s - (1 - s) / 2) := by
    unfold envelope
    rw [show (e : ℝ) / 7 = (1 / 7) * e by ring, show 2 * (e : ℝ) / 11 = (2 / 11) * e by ring,
      show 2 * (e : ℝ) / 9 = (2 / 9) * e by ring, ← hscale (1 / 7), ← hscale (2 / 11),
      ← hscale (2 / 9)]
    field_simp
  rw [hscaled] at henv
  have hs : Finset.Ico (u + 1) (m + 1) = Finset.Ioc u m := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_consecutive z (n := u + 1) (by omega) (by omega),
    Finset.Ico_add_one_right_eq_Icc, hs]
  nlinarith only [hs₁, hs₂, hs₃, hsum, hpaired, hlimit', hs0, henv]

end Erdos361.Certificates.T3UpperRanks
