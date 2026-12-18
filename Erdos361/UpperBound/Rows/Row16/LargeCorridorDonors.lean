module

public import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.MiddleInverse
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Primes

import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.IntervalCases

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two translated Lev donors of the late Row 16 corridor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

private theorem small_donor_type {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : d * k ≤ 2) :
    (d = 2 ∧ k = 1) ∨ (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) := by
  have hd₂ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₂ := (Nat.le_mul_of_pos_left k hd).trans hdk
  by_cases hd' : d = 2
  · rw [hd'] at hdk
    omega
  · omega

/-- Full-prefix Lev intervals force any corridor counterexample into the last triangle. -/
theorem large_corridor_triangle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 2 * ((2 * s - 1 / 6) / 7) ≤ a) (ha₁ : a ≤ 1 / 7)
    (hex : (2 * s - 1 / 6) / 7 < P s) :
    5 / 16 ≤ s ∧ (6 - 16 * s) / 7 ≤ a := by
  have hm : 23 / 378 < P s := by linarith
  have hs : 0 ≤ s := by linarith
  obtain ⟨D⟩ := A10.exists_prefixDonor hP hs (by linarith only [hm])
  have hquarter :=
    ((middleThreshold_twelve_fifth (s := 1 / 4) (by norm_num) le_rfl).scaledPrefixBound 0 (1 / 7)).restrict
      (by decide : 12 ∣ 60)
  have hPq := hquarter.profile_le hP hS (by linarith only [ha₀, hs₀]) ha₁
  have hPq' : P (1 / 4) ≤ 1 / 20 := by norm_num at hPq; exact hPq
  have hqb : 1 / 4 ≤ D.b := by
    by_contra! h
    have hmono := Shared.profile_monotone hP.toIsProfile h.le
    rw [← D.mass_eq] at hmono
    linarith only [hmono, hPq', hm]
  have hb : P s + 1 / 5 ≤ D.b := by
    have hp := Shared.profile_sub_le hP.toIsProfile hqb
    rw [← D.mass_eq] at hp
    linarith only [hp, hPq']
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hle := mul_le_mul_of_nonneg_right hprod (show 0 ≤ P s by linarith only [hm])
    linarith only [hle, D.span, D.b_le, ha₀, hs₀, hex]
  have hdvd (j : ℕ) (hj : j ∣ 60) : ∀ᶠ n in U, j ∣ n := hS.mono fun _ hn => hj.trans hn.1
  rcases small_donor_type D.d_pos D.k_pos hdk with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · exfalso
    apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [ha₁, hs₁, D.b_le, hm], by linarith only [ha₀, hs₀, hb, hm]⟩
  · exfalso
    apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [ha₁, hs₁, D.b_le, hm], by linarith only [ha₀, hs₀, hb, hm]⟩
  · have hleft : (6 - 16 * s) / 7 ≤ a := by
      by_contra! h
      apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd])
        (hdvd _ (by simp [hd]))
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
      exact ⟨by linarith only [h, D.b_le, hex], by linarith only [ha₀, hs₀, hb, hm]⟩
    exact ⟨by linarith only [hleft, ha₁], hleft⟩

private theorem short_donor_intervals {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hs₀ : 5 / 16 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 2 / 15 ≤ a) (ha₁ : a ≤ 1 / 7) (hp : (2 * s - 1 / 6) / 7 - a / 3 < P (s - a)) :
    ∃ D : A10.PrefixDonor U S P a (s - a), D.d = 1 ∧ D.k = 1 ∧
      ∀ h : ℕ, 3 ≤ h → h ≤ 5 → D.left h ≤ (h : ℝ) / 7 + 1 / 56 ∧ (9 * h : ℝ) / 56 ≤ D.right h := by
  have hR : (11 : ℝ) / 168 ≤ (2 * s - 1 / 6) / 7 := by linarith only [hs₀]
  have hpos : 0 < P (s - a) := by linarith only [hp, hR, ha₁]
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (by linarith only [hs₀, ha₁]) hpos
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hle := mul_le_mul_of_nonneg_right hprod hpos.le
    linarith only [hle, D.span, D.b_le, hp, hs₁, ha₀, hR]
  have hdvd (j : ℕ) (hj : j ∣ 60) : ∀ᶠ n in U, j ∣ n := h60.mono fun _ hn => hj.trans hn
  rcases small_donor_type D.d_pos D.k_pos hdk with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · exfalso
    have hspan := D.span
    norm_num [hd, hk] at hspan
    apply D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd]) (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [D.b_le, hp, hs₁, ha₁, hR], by linarith only [hspan, hp, hR, ha₀]⟩
  · have hspan := D.span
    norm_num [hd, hk] at hspan
    have hno₆ := D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd]) (hdvd _ (by simp [hd]))
    have hno₇ := D.no_straddle_of_dvd hP (h := 7) (by simp [hk]) (by simp [hd]) (hdvd _ (by simp [hd]))
    have h₆ : D.right 6 ≤ 1 := le_of_not_gt fun h => hno₆ ⟨by
      norm_num [A10.PrefixDonor.left, hd, hk]
      linarith only [D.b_le, hpos, ha₁, hs₁], h⟩
    have h₇ : 1 ≤ D.left 7 := le_of_not_gt fun h => hno₇ ⟨h, by
      norm_num [A10.PrefixDonor.right, hd, hk]
      linarith only [hspan, hp, hR, ha₀]⟩
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at h₆ h₇
    refine ⟨D, hd, hk, fun h hl hu => ?_⟩
    interval_cases h <;> norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] <;>
      exact ⟨by linarith only [h₆, hp, hR, ha₁], by linarith only [h₇, hp, hR, ha₁]⟩
  · exfalso
    have hspan := D.span
    norm_num [hd, hk] at hspan
    apply D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd]) (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [D.b_le, hp, hs₁, hR], by linarith only [hspan, hp, hR, ha₀]⟩

private theorem complement_hit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t ζ : ℝ} {z : ℕ → ℕ} (hP : StandingProfile U S P a)
    (D : A10.PrefixDonor U S P a t) (hd : D.d = 1) {h j : ℕ} (hh : 2 * D.k ≤ h)
    (hz : ∀ᶠ n in U, z n ∈ S n) (hzlim : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ))
    (hpos : 0 < 1 - (j : ℝ) * ζ) (hlo : D.left h < 1 - (j : ℝ) * ζ)
    (hhi : 1 - (j : ℝ) * ζ < D.right h) : ∀ᶠ n in U, n ∈ S n := by
  let w := fun n => n - j * z n
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hzlim.const_mul (j : ℝ))
  have hjn : ∀ᶠ n in U, j * z n ≤ n := by
    filter_upwards [hlim.eventually (lt_mem_nhds hpos), hP.le_atTop (eventually_gt_atTop 0)] with n hn hp
    have hp' : (0 : ℝ) < n := Nat.cast_pos.mpr hp
    have h : (j : ℝ) * (z n : ℝ) ≤ n := by
      change 0 < 1 - (j : ℝ) * ((z n : ℝ) / n) at hn
      rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hp', one_mul] at hn
      exact hn.le
    exact_mod_cast h
  have hwlim : Tendsto (fun n => (w n : ℝ) / n) U (𝓝 (1 - (j : ℝ) * ζ)) := by
    apply hlim.congr'
    filter_upwards [hjn, hP.le_atTop (eventually_gt_atTop 0)] with n hjn hp
    have hp' : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [w, Nat.cast_sub hjn, sub_div, div_self hp', mul_div_assoc]
  filter_upwards [(D.lower_limit h).eventually_lt hwlim hlo, hwlim.eventually_lt (D.upper_limit h) hhi,
    D.contains h hh, hP.le_atTop (eventually_gt_atTop 0), hz, hjn] with n hlo hhi hD hn hz hjn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hDlo : D.lower h n ≤ w n := by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hlo).le
  have hDhi : (w n : ℝ) ≤ D.upper h n := ((div_lt_div_iff_of_pos_right hn').mp hhi).le
  have hclass : (w n : ZMod D.d) = h * D.r := by
    have : Subsingleton (ZMod D.d) := by rw [hd]; infer_instance
    exact Subsingleton.elim _ _
  have hmem := (S n).add_mem (hD (w n) hclass hDlo hDhi)
    ((S n).nsmul_mem hz j)
  change w n + j * z n ∈ S n at hmem
  simpa only [w, Nat.sub_add_cancel hjn] using hmem

/-- After the last-window cap, the shorter donor omits the middle interval and
reflection bounds the two remaining ends below the ramp. -/
theorem large_corridor_finish {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hs₀ : 5 / 16 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 2 / 15 ≤ a) (ha₁ : a ≤ 1 / 7) (hW : windowMass P a s ≤ a / 3) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  by_contra! hex
  have hp : (2 * s - 1 / 6) / 7 - a / 3 < P (s - a) := by unfold windowMass at hW; linarith
  obtain ⟨D, hd, hk, hI⟩ := short_donor_intervals hP h60 hs₀ hs₁ ha₀ ha₁ hp
  have hgap := (Shared.exclusion U S P (5 / 28) (31 / 112) hP.toIsProfile hP.omits ?_).2
  · have hgap' : P (5 / 28) = P (31 / 112) := by
      apply le_antisymm (Shared.profile_monotone hP.toIsProfile (by norm_num))
      apply le_of_forall_pos_le_add
      intro δ hδ
      let ε := min (δ / 2) (1 / 100)
      have hε : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε₁ : ε ≤ δ / 2 := min_le_left _ _
      have hε₂ : ε ≤ 1 / 100 := min_le_right _ _
      have hconst := hgap (5 / 28 + ε) (31 / 112 - ε) (by linarith)
        (by linarith only [hε₂]) (by linarith only [hε₂]) (by linarith)
      have hL := Shared.profile_sub_le hP.toIsProfile (show 5 / 28 ≤ 5 / 28 + ε by linarith)
      have hR := Shared.profile_sub_le hP.toIsProfile (show 31 / 112 - ε ≤ 31 / 112 by linarith)
      linarith
    have hleft := Row20.centered_le_radius hP (by linarith only [ha₀])
      (h := 6) (ρ := 1 / 30) (by decide) (by norm_num) (by norm_num; exact ha₀) (by norm_num; linarith only [ha₁])
    norm_num at hleft
    rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha₀, add_zero] at hleft
    have hsmall := Shared.profile_monotone hP.toIsProfile (show (5 : ℝ) / 28 ≤ 1 / 5 by norm_num)
    have hright := reflectedShell_minimum hP (by linarith only [ha₀]) 3
      (t := 31 / 112) (s := s) (by norm_num) (by linarith only [hs₀])
    norm_num only [Nat.cast_ofNat] at hright
    have hright' : P s - P (31 / 112) ≤ 13 / 420 := hright.trans (max_le
      (by linarith only [ha₀]) (by linarith only [ha₁, hs₁]))
    linarith only [hgap', hleft, hsmall, hright', hs₀, hex]
  · intro z ζ hlo hhi hz hzlim
    by_cases hfirst : ζ < 23 / 112
    · have h := hI 4 (by decide) (by decide)
      norm_num at h
      exact complement_hit hP D hd (h := 4) (j := 2) (by norm_num [hk]) hz hzlim
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    by_cases hsecond : ζ < 15 / 56
    · have h := hI 5 (by decide) (by decide)
      norm_num at h
      exact complement_hit hP D hd (h := 5) (j := 1) (by norm_num [hk]) hz hzlim
        (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
    have h := hI 3 (by decide) (by decide)
    norm_num at h
    exact complement_hit hP D hd (h := 3) (j := 2) (by norm_num [hk]) hz hzlim
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)

end Erdos361.Row16
