module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauDonor
import Erdos361.Exact.EighthPlateauLargeGap
import Erdos361.Exact.EighthPlateauProjection
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minima on the plateau at three eighths

The pair and triple bounds restrict the mass of a shorter prefix.
Positive mass there would force an interval of sums across the gap,
a representation of the target, or a contradiction to the donor bound.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At minimum scale at least a quarter, the threefold interval
forces the whole prefix to end by one third. -/
private theorem eighth_plateau_whole (D : EighthPlateauData U S P a s) (ha : 1 / 4 ≤ a) :
    P (1 / 3) - P (1 / 4) = 1 / 12 := by
  have hm := D.hm
  have hu := D.hu
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, hab, hbs, he, hspan, _, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (by linarith [D.hl]) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd₁ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₁ := (Nat.le_mul_of_pos_left j hd).trans hdj
  obtain ⟨rfl, rfl⟩ : d = 1 ∧ j = 1 := by omega
  norm_num at hspan
  have hb : b ≤ 1 / 3 := by
    by_contra! h
    have hh := hfill 3 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hh.and D.hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ ha, sub_zero]
  linarith [profile_monotone D.hP.toIsProfile hb,
    profile_monotone D.hP.toIsProfile (show 1 / 3 ≤ s by linarith [D.hl])]

/-- A shorter prefix of positive mass would have step one and
Lev parameter at most three. All three choices are impossible. -/
private theorem eighth_plateau_positive (D : EighthPlateauData U S P a s)
    {t : ℝ} (ht : t = min s ((1 + a) / 3) - a)
    (ha : 2 / 15 < a) (hpa : 1 / 6 < a + P t)
    (hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t) (hp : 0 < P t) : False := by
  have hu := D.hu
  have ht₀ : 0 ≤ t := by
    by_contra! h
    exact hp.ne' (profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale t (by linarith))
  have ht₁ : t ≤ s - a := by linarith [min_le_left s ((1 + a) / 3)]
  have ht₂ : t ≤ (1 + a) / 3 - a := by linarith [min_le_right s ((1 + a) / 3)]
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbt, _, hspan, hw, hlim, _, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP ht₀ hp
  have hdouble : 2 * a + 2 * P t ≤ s := by
    by_contra! h
    have hdj : d * j ≤ 1 := by
      by_contra! h'
      have hprod : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h'
      linarith [mul_le_mul_of_nonneg_right hprod hp.le]
    have hd₁ := (Nat.le_mul_of_pos_right d hj).trans hdj
    have hj₁ := (Nat.le_mul_of_pos_left j hd).trans hdj
    obtain ⟨rfl, rfl⟩ : d = 1 ∧ j = 1 := by omega
    apply eighth_plateau_no_double D (L := 2 * a + 2 * (b - a) - 2 * P t) (by linarith) h
    intro u v hu hv
    have hh := hfill 2 (by decide) u v (by norm_num; linarith) (by norm_num; linarith)
    exact hh.mono fun _ hn z => hn z (Subsingleton.elim _ _)
  have ha' : a < 13 / 80 := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have hp' : 7 / 240 < P t := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have hprod : (4 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hd₁ : d = 1 := by
    by_contra h
    have hd₂ : 2 ≤ d := by omega
    have hmul := Nat.mul_le_mul_right j hd₂
    obtain rfl : j = 1 := by omega
    have hh := hfill 6 (by decide) 1 1
      (by interval_cases d <;> norm_num <;> linarith)
      (by interval_cases d <;> norm_num at hspan ⊢ <;> linarith)
    obtain ⟨n, hn, h420, hmiss⟩ := (hh.and (D.hS.and D.hP.omits)).exists
    have hd6 : d ∣ 6 := by interval_cases d <;> decide
    have hr : (n : ZMod d) = (6 : ℕ) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd6.trans ((by decide : 6 ∣ 420).trans h420.1)),
        (ZMod.natCast_eq_zero_iff 6 d).mpr hd6, zero_mul]
    exact hmiss (hn n hr (by simp) (by simp))
  subst d
  simp only [Nat.cast_one, one_mul] at hspan hw
  rcases hj.eq_or_lt with rfl | hj'
  · norm_num at hspan hw hfill
    exact eighth_plateau_first D ht ha ha' hp' hpa hmin hdouble hspan (by linarith) hfill
  have h₆ : 1 ≤ 6 * a + 2 * j * (b - a) - j * (j + 1) * P t := by
    by_contra! h
    have hh := hfill 6 (by omega) 1 1 (by simpa using h)
      (by interval_cases j <;> norm_num at hspan ⊢ <;> linarith)
    obtain ⟨n, hn, hmiss⟩ := (hh.and D.hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  exact eighth_plateau_donor D.hP ht hu ha ha' hp' hpa hmin hbt hj' hj₃ hspan hw h₆ hlim hblock

/-- Above minimum scale one eighth the profile fills the first interval. -/
theorem eighth_plateau_large (D : EighthPlateauData U S P a s)
    (hcap : WindowPairCap P a) (ha : 1 / 8 < a) :
    P (1 / 3) - P (1 / 4) = 1 / 12 := by
  let r := min s ((1 + a) / 3)
  let t := r - a
  have hu := D.hu
  have hm := D.hm
  have hr : r ≤ s := min_le_left _ _
  have hr' : r ≤ (1 + a) / 3 := min_le_right _ _
  have hscale : a ≤ s := by
    by_contra! h
    linarith [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale s h.le]
  have ht : t = r - a := rfl
  have h₀ : 0 ≤ t := sub_nonneg.mpr (le_min hscale (by linarith))
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a) (by linarith)
  have hpair := hcap t t h₀ h₀ (by linarith)
  rw [windowMass, hz] at hpair
  have hproj : P r - P t ≤ a / 3 := eighth_plateau_projection D ha
  have hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t := by
    have hsite := profile_sub_le D.hP.toIsProfile hr
    rcases min_choice s ((1 + a) / 3) with h | h
    · change r = s at h
      linarith [le_max_right (s - 1 / 3) (a / 3)]
    · change r = (1 + a) / 3 at h
      linarith [le_max_left (s - 1 / 3) (a / 3)]
  have ha' : 2 / 15 < a := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have hpa : 1 / 6 < a + P t := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  rcases le_or_gt (P t) 0 with hp | hp
  · apply eighth_plateau_whole D
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  exact (eighth_plateau_positive D rfl ha' hpa hmin hp).elim

end Erdos361.Reciprocal
