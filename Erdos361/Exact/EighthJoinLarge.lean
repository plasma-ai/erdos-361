module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinLargeDonor
import Erdos361.Exact.EighthJoinLargeGap
import Erdos361.Exact.EighthJoinLargeTriple
import Erdos361.Exact.FifthRiseInterior
import Erdos361.Exact.FifthRiseLarge
import Erdos361.Exact.FifthsLarge
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minima at the switch to the rise

If a short prefix has positive mass, its double must cross the
cutoff. Extending the profile into the rise then gives the first
band of order five.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At minimum scale at least a quarter, the threefold interval
forces the whole prefix to end by one third. -/
private theorem eighth_join_large_whole (D : EighthJoinData U S P a) (hs : s = 23 / 60)
    (ha : 1 / 4 ≤ a) :
    P (1 / 3) - P (1 / 4) = 1 / 12 := by
  have hm : P s = 1 / 12 := by rw [hs, D.hm]
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, hab, hbs, he, hspan, _, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (by linarith) hp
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
    profile_monotone D.hP.toIsProfile (show 1 / 3 ≤ s by linarith)]

/-- A shorter prefix of positive mass would have step one and
Lev parameter at most three. A double crossing the cutoff then
forces the alternative on the rise. -/
private theorem eighth_join_large_positive (D : EighthJoinData U S P a) (hs : s = 23 / 60)
    {t : ℝ} (ht : t = min s ((1 + a) / 3) - a)
    (ha : 2 / 15 ≤ a) (hpa : 1 / 6 ≤ a + P t) (hpair : P t ≤ a / 4)
    (hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t) (hp : 0 < P t) :
    P (1 / 5) - P (1 / 6) = 1 / 30 := by
  by_contra hband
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
    obtain ⟨w, hw, hw', hmass⟩ := eighth_join_large_double D hs
      (L := 2 * a + 2 * (b - a) - 2 * P t) (by linarith) h (by
        intro u v hu hv
        have hh := hfill 2 (by decide) u v (by norm_num; linarith) (by norm_num; linarith)
        exact hh.mono fun _ hn z => hn z (Subsingleton.elim _ _))
    have hS : ∀ᶠ n in U, FifthRiseRange w n ∧ 0 < leastPositive (S n) := by
      filter_upwards [D.hS] with n ⟨hd, hx⟩
      exact ⟨⟨(by decide : 420 ∣ 4620).trans hd, Or.inr ((by decide : 11 ∣ 4620).trans hd)⟩, hx⟩
    obtain ⟨r, E⟩ := fifth_rise_data hw hw' D.hP hS hmass.ge
    have h30 : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n) :=
      D.hS.mono fun _ hn => ⟨(by decide : 30 ∣ 4620).trans hn.1, hn.2⟩
    exact hband (fifths_large D.hP h30 (by linarith) (fifth_rise_large E (by linarith [E.hu])))
  have ha' : a ≤ 13 / 80 := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have hp' : 7 / 240 ≤ P t := by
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
    obtain ⟨n, hn, h4620, hmiss⟩ := (hh.and (D.hS.and D.hP.omits)).exists
    have hd6 : d ∣ 6 := by interval_cases d <;> decide
    have hr : (n : ZMod d) = (6 : ℕ) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd6.trans ((by decide : 6 ∣ 4620).trans h4620.1)),
        (ZMod.natCast_eq_zero_iff 6 d).mpr hd6, zero_mul]
    exact hmiss (hn n hr (by simp) (by simp))
  subst d
  simp only [Nat.cast_one, one_mul] at hspan hw
  rcases hj.eq_or_lt with rfl | hj'
  · norm_num at hspan hw hfill
    exact eighth_join_large_first D hs ht ha ha' hp' hpa hmin hdouble hspan (by linarith) hfill
  have h₆ : 1 ≤ 6 * a + 2 * j * (b - a) - j * (j + 1) * P t := by
    by_contra! h
    have hh := hfill 6 (by omega) 1 1 (by simpa using h)
      (by interval_cases j <;> norm_num at hspan ⊢ <;> linarith)
    obtain ⟨n, hn, hmiss⟩ := (hh.and D.hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  exact eighth_join_large_donor D.hP ht hs ha ha' hp' hpa hmin hbt hj' hj₃ hspan hw h₆ hlim hblock

/-- At the switch, a large minimum forces the quarter interval or
the first band of order five to be full. -/
theorem eighth_join_large (D : EighthJoinData U S P a) (ha : 18 / 145 < a)
    (hc : LongThirdCap U S P) :
    P (1 / 3) - P (1 / 4) = 1 / 12 ∨ P (1 / 5) - P (1 / 6) = 1 / 30 := by
  let s : ℝ := 23 / 60
  let r := min s (min ((1 + a) / 3) (3 * a))
  let t := r - a
  have hs : s = 23 / 60 := rfl
  have hm : P s = 1 / 12 := D.hm
  have hr : r ≤ s := min_le_left _ _
  have hr' : r ≤ min ((1 + a) / 3) (3 * a) := min_le_right _ _
  obtain ⟨hr₁, hr₂⟩ := le_min_iff.mp hr'
  have hscale : a ≤ s := by
    by_contra! h
    linarith [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale s h.le]
  have ht : t = r - a := rfl
  have h₀ : 0 ≤ t := by
    refine sub_nonneg.mpr (le_min hscale (le_min ?_ (by linarith)))
    rw [hs] at hscale
    linarith
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a) (by linarith)
  have hcap := hc (leastPositive_actualPeriod D.hP (by linarith))
  have hpair := hcap t t h₀ h₀ (by linarith)
  rw [windowMass, hz] at hpair
  have hproj : P r - P t ≤ a / 3 := eighth_join_large_triple D ha hc
  have hsite := profile_sub_le D.hP.toIsProfile hr
  have hr₃ : r = min s ((1 + a) / 3) := by
    have h : r < 3 * a := by
      rw [hm, hs] at hsite
      linarith only [hpair, hproj, hsite, ha]
    unfold r at h ⊢
    rw [← min_assoc] at h ⊢
    rcases min_choice (min s ((1 + a) / 3)) (3 * a) with he | he
    · exact he
    · exact (h.ne he).elim
  have hmin : 1 / 12 - max (s - 1 / 3) (a / 3) ≤ P t := by
    rw [hm, hr₃] at hsite
    rw [hr₃] at hproj
    rcases min_choice s ((1 + a) / 3) with h | h
    · rw [h, hm] at hproj
      linarith only [hproj, le_max_right (s - 1 / 3) (a / 3)]
    · rw [h] at hsite hproj
      linarith only [hsite, hproj, le_max_left (s - 1 / 3) (a / 3)]
  have ha' : 2 / 15 ≤ a := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have hpa : 1 / 6 ≤ a + P t := by
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  rcases le_or_gt (P t) 0 with hp | hp
  · left
    apply eighth_join_large_whole D hs
    rcases max_choice (s - 1 / 3) (a / 3) with h | h <;> linarith
  have ht' : t = min s ((1 + a) / 3) - a := by rw [ht, hr₃]
  exact Or.inr (eighth_join_large_positive D hs ht' ha' hpa (by linarith) hmin hp)

end Erdos361.Reciprocal
