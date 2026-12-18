module

public import Erdos361.UpperBound.Rows.Row16.R40Prefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inclusive Lev conductors for the retained prefix in G15 -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- The rational retained-prefix cap in the nearest-window argument. -/
noncomputable def g15PrefixCap (p : ℝ) : ℝ := p ^ 2 / (1 + p - p ^ 2 / 4)

/-- The lower-strip conductor height at a surviving order. -/
noncomputable def g15LowerConductor (d : ℕ) : ℝ :=
  2 * (11 / 120) - (5 * (d : ℝ) / 3) * (11 / 120) ^ 2

/-- The upper-strip conductor height at a surviving order. -/
noncomputable def g15UpperConductor (d : ℕ) : ℝ :=
  if d = 7 then 76 / 729 else 3 / (5 * (d : ℝ))

private theorem g15_denominator_gt_one {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 5) :
    1 < 1 + p - p ^ 2 / 4 := by
  nlinarith only [mul_pos hp (show 0 < 4 - p by linarith only [hp'])]

/-- The rational prefix allowance is positive on a positive cutoff. -/
theorem g15_prefixCap_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 5) :
    0 < g15PrefixCap p :=
  div_pos (pow_pos hp 2) (by linarith only [g15_denominator_gt_one hp hp'])

/-- The rational prefix allowance is at least five sixths of its numerator. -/
theorem g15_prefixCap_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 5) :
    (5 / 6) * p ^ 2 ≤ g15PrefixCap p := by
  have hD := g15_denominator_gt_one hp hp'
  have hs := sq_nonneg p
  have hD' : 1 + p - p ^ 2 / 4 ≤ 6 / 5 := by linarith only [hp', hs]
  unfold g15PrefixCap
  apply (le_div_iff₀ (by linarith only [hD])).mpr
  calc
    _ ≤ (5 / 6 * p ^ 2) * (6 / 5) :=
      mul_le_mul_of_nonneg_left hD' (by positivity)
    _ = p ^ 2 := by ring

private theorem g15_prefixCap_ratio {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 5) :
    p / g15PrefixCap p ≤ 1 / p + 1 := by
  have hD := g15_denominator_gt_one hp hp'
  have hD₀ : 0 < 1 + p - p ^ 2 / 4 := by linarith only [hD]
  have heq : p / g15PrefixCap p = 1 / p + 1 - p / 4 := by
    unfold g15PrefixCap
    field_simp [hp.ne', hD₀.ne']
  linarith only [heq, hp]

/-- A positive prefix excess above the rational allowance has conductor envelope below one. -/
theorem g15_prefixCap_envelope {p z : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 5)
    (hlo : g15PrefixCap p ≤ z) (hhi : z ≤ p) : prefixConductorEnvelope p z < 1 := by
  let q := g15PrefixCap p
  have hq : 0 < q := g15_prefixCap_pos hp hp'
  have hz : 0 < z := hq.trans_le hlo
  have hD := g15_denominator_gt_one hp hp'
  have hD₀ : 0 < 1 + p - p ^ 2 / 4 := by linarith only [hD]
  have hq' : q < p ^ 2 := by
    dsimp [q, g15PrefixCap]
    apply (div_lt_iff₀ hD₀).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left hD (pow_pos hp 2)
  have hratio : p ^ 2 / q = 1 + p - p ^ 2 / 4 := by
    dsimp [q, g15PrefixCap]
    field_simp [hp.ne', hD₀.ne']
  have hmono : prefixConductorEnvelope p z ≤ prefixConductorEnvelope p q := by
    have hprod : q * z ≤ p ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hlo.trans hhi) hhi hz.le hp.le
    have heq : (prefixConductorEnvelope p q - prefixConductorEnvelope p z) * (q * z) =
        (z - q) * (p ^ 2 - q * z / 4) := by
      unfold prefixConductorEnvelope
      field_simp [hq.ne', hz.ne']
      ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (heq ▸ mul_nonneg (sub_nonneg.mpr hlo)
      (by nlinarith only [hprod, sq_nonneg p])) (mul_pos hq hz))
  apply hmono.trans_lt
  unfold prefixConductorEnvelope
  rw [hratio]
  linarith only [hq']

private theorem tail_weaken {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ}
    {c C : ℝ} (hle : c ≤ C) (htail : LabelTail U S d 0 c) : LabelTail U S d 0 C := by
  intro ε hε
  filter_upwards [htail ε hε] with n hn
  intro z hz hbound
  exact hn z hz ((mul_le_mul_of_nonneg_right (show c + ε ≤ C + ε by linarith only [hle]) (Nat.cast_nonneg n)).trans hbound)

private theorem g15_lower_order_conductor {p z : ℝ} {d : ℕ}
    (hp : 11 / 120 ≤ p) (hp' : p ≤ 1 / 5) (hd : 7 ≤ d) (hz : g15PrefixCap p ≤ z) :
    2 * p - 2 * (d : ℝ) * z ≤ g15LowerConductor d := by
  have hdR : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hcoef : 2 ≤ (5 * (d : ℝ) / 3) * (p + 11 / 120) := by
    have hh := mul_le_mul (show (5 * 7 / 3 : ℝ) ≤ 5 * (d : ℝ) / 3 by
      linarith only [hdR]) (show (11 / 60 : ℝ) ≤ p + 11 / 120 by linarith only [hp])
      (by linarith only [hp]) (by linarith only [hdR])
    norm_num at hh
    linarith only [hh]
  have hdec := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hcoef)
  have hsmall := (g15_prefixCap_lower (show 0 < p by linarith only [hp]) hp').trans hz
  have hz' := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * (d : ℝ) by positivity)
  unfold g15LowerConductor
  nlinarith only [hdec, hz']

/-- The uniform conductor bound at Lev parameter one. -/
theorem g15_upper_order_conductor_one {p z : ℝ} {d : ℕ}
    (hp : 0 < p) (hp' : p ≤ 1 / 5) (hd : 0 < d) (hz : g15PrefixCap p ≤ z) :
    2 * p - 2 * (d : ℝ) * z ≤ 3 / (5 * (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsmall := (g15_prefixCap_lower hp hp').trans hz
  have hz' := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2 * (d : ℝ) by positivity)
  have heq : (5 * (d : ℝ) / 3) * (p - 3 / (5 * (d : ℝ))) ^ 2 =
      3 / (5 * (d : ℝ)) - (2 * p - (5 * (d : ℝ) / 3) * p ^ 2) := by
    field_simp [hdR.ne']
    ring
  have hsq : 0 ≤ 3 / (5 * (d : ℝ)) - (2 * p - (5 * (d : ℝ) / 3) * p ^ 2) :=
    heq ▸ mul_nonneg (by positivity) (sq_nonneg _)
  linarith only [hsq, hz']

/-- A strictly excessive retained prefix on the lower strip has one of the
four conductors in G15, all from the first Lev parameter. -/
theorem g15_lower_retained_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a p : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hp : 11 / 120 ≤ p) (hp' : p ≤ 39 / 200) (hex : g15PrefixCap p < P p) :
    ∃ d : ℕ, (d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11) ∧ LabelTail U S d 0 (g15LowerConductor d) := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : p ≤ 1 / 5 := by linarith only [hp']
  have hz := g15_prefixCap_pos hp₀ hp₁
  have hz' : g15PrefixCap p ≤ p := hex.le.trans (Shared.profile_le_self hP.toIsProfile hp₀.le)
  have henv := g15_prefixCap_envelope hp₀ hp₁ le_rfl hz'
  obtain ⟨d, k, hd, hk, hno, hpack, htail⟩ := r40_densePrefix_tail hP h60 hp₀.le hz henv hex
  have hratio := g15_prefixCap_ratio hp₀ hp₁
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 11 / 120) hp
  have hlim : p / g15PrefixCap p < 12 := by linarith only [hratio, hinv]
  have hdk : d * k < 12 := by
    have h := ((lt_div_iff₀ hz).mpr hpack).trans hlim
    exact_mod_cast h
  have hdhi := Nat.le_mul_of_pos_right d hk
  have hk' : k = 1 := by
    by_contra h
    have hh := Nat.mul_le_mul hd (show 2 ≤ k by omega)
    omega
  subst k
  have hcases : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 := by
    have hdhi' : d ≤ 11 := by omega
    interval_cases d <;> first | exact (hno (by decide)).elim | norm_num
  refine ⟨d, hcases, tail_weaken ?_ htail⟩
  norm_num only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, one_mul]
  exact g15_lower_order_conductor hp hp₁ hd (z := g15PrefixCap p) le_rfl

/-- A strictly excessive retained prefix on the upper strip has one of the
five conductors in G15. Only order seven requires the second Lev parameter. -/
theorem g15_upper_retained_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a p : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hp : 2 / 27 ≤ p) (hp' : p ≤ 19 / 120)
    (hex : max (g15PrefixCap p) (p / 14) < P p) :
    ∃ d : ℕ, (d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13) ∧
      LabelTail U S d 0 (g15UpperConductor d) := by
  let z := max (g15PrefixCap p) (p / 14)
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : p ≤ 1 / 5 := by linarith only [hp']
  have hq : g15PrefixCap p ≤ z := le_max_left _ _
  have hz := (g15_prefixCap_pos hp₀ hp₁).trans_le hq
  have hz' : z ≤ p := hex.le.trans (Shared.profile_le_self hP.toIsProfile hp₀.le)
  have henv := g15_prefixCap_envelope hp₀ hp₁ hq hz'
  obtain ⟨d, k, hd, hk, hno, hpack, htail⟩ := r40_densePrefix_tail hP h60 hp₀.le hz henv hex
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hProd : (d : ℝ) ≤ d * (k : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR hdR.le
  have hdlt : d < 14 := by
    have hpz : p / 14 ≤ z := le_max_right _ _
    have hle : (d : ℝ) * (p / 14) ≤ (d : ℝ) * k * z :=
      mul_le_mul hProd hpz (by positivity) (by positivity)
    have hlt : (d : ℝ) * (p / 14) < 14 * (p / 14) := by
      linarith only [hle, hpack]
    exact_mod_cast (lt_of_mul_lt_mul_right hlt (by positivity : 0 ≤ p / 14))
  have hratio := g15_prefixCap_ratio hp₀ hp₁
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 27) hp
  have hlim : p < 16 * g15PrefixCap p := by
    have hh : p / g15PrefixCap p < 16 := by linarith only [hratio, hinv]
    exact (div_lt_iff₀ (g15_prefixCap_pos hp₀ hp₁)).mp hh
  have hdk : d * k < 16 := by
    have hh := (mul_le_mul_of_nonneg_left hq (show 0 ≤ (d : ℝ) * k by positivity)).trans_lt
      (hpack.trans hlim)
    exact_mod_cast (lt_of_mul_lt_mul_right hh (g15_prefixCap_pos hp₀ hp₁).le)
  have hcases : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13 := by
    have hdhi : d ≤ 13 := by omega
    interval_cases d <;> first | exact (hno (by decide)).elim | norm_num
  refine ⟨d, hcases, tail_weaken ?_ htail⟩
  by_cases hk₁ : k = 1
  · subst k
    have h₁ := g15_upper_order_conductor_one hp₀ hp₁ (show 0 < d by omega) hq
    norm_num only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, one_mul]
    by_cases h₇ : d = 7
    · subst d
      norm_num [g15UpperConductor] at h₁ ⊢
      linarith only [h₁]
    · simpa [g15UpperConductor, h₇] using h₁
  · have hk₂ : k = 2 := by
      by_contra h
      have hh := Nat.mul_le_mul hd (show 3 ≤ k by omega)
      omega
    subst k
    have h₇ : d = 7 := by omega
    subst d
    have hsmall := (g15_prefixCap_lower hp₀ hp₁).trans hq
    have hdec := mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 35 * (p + 2 / 27) - 4 by linarith only [hp])
    norm_num [g15UpperConductor]
    nlinarith only [hsmall, hdec]

end Erdos361.Row16
