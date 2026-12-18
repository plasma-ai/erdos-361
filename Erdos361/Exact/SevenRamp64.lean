module

public import Erdos361.Exact.SevenRampData
import Erdos361.Exact.SevenRampImage
import all Erdos361.Exact.SevenEndMidEquality
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional point at twenty-seven sixty-fourths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- An interval with positive mass has first and last members whose
limiting scales are separated by at least that mass. -/
private theorem seven_ramp_span {l r : ℝ} (hP : StandingProfile U S P a) (hl : 0 ≤ l)
    (hlr : l ≤ r) (hp : P l < P r) :
    ∃ (x y : ℕ → ℕ) (u v : ℝ), l ≤ u ∧ v ≤ r ∧ P r - P l ≤ v - u ∧
      (∀ᶠ n in U, x n ∈ S n) ∧ (∀ᶠ n in U, y n ∈ S n) ∧
      Tendsto (fun n => (x n : ℝ) / n) U (𝓝 u) ∧ Tendsto (fun n => (y n : ℝ) / n) U (𝓝 v) := by
  classical
  let X (n : ℕ) := (Finset.Ioc ⌊l * n⌋₊ ⌊r * n⌋₊).filter (· ∈ S n)
  have hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P r - P l)) := by
    refine ((hP.tendsto r).sub (hP.tendsto l)).congr' (Eventually.of_forall fun n => ?_)
    have h := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlr (Nat.cast_nonneg n))
    simp [prefixDensity, semigroupPrefixCard_eq_add (S n) h, add_div, X]
  have hne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hX.eventually (lt_mem_nhds (sub_pos.mpr hp))] with n hn
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hn
    simp at hn
  let x (n : ℕ) := if h : (X n).Nonempty then (X n).min' h else 0
  let y (n : ℕ) := if h : (X n).Nonempty then (X n).max' h else 0
  have hx : ∀ᶠ n in U, x n ∈ X n := hne.mono fun n h => by
    simp only [x, dite_eq_left h, Finset.min'_mem]
  have hy : ∀ᶠ n in U, y n ∈ X n := hne.mono fun n h => by
    simp only [y, dite_eq_left h, Finset.max'_mem]
  have hlim (z : ℕ → ℕ) (hz : ∀ᶠ n in U, z n ∈ X n) :=
    boundedTendsto U (fun n => (z n : ℝ) / n) l r (by
      filter_upwards [hz, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn'
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      exact ⟨(le_div_iff₀ hpos).mpr ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast h₁)),
        (div_le_iff₀ hpos).mpr ((Nat.cast_le.mpr h₂).trans
          (Nat.floor_le (mul_nonneg (hl.trans hlr) hpos.le)))⟩)
  obtain ⟨u, hu, -, hxu⟩ := hlim x hx
  obtain ⟨v, -, hv, hyv⟩ := hlim y hy
  refine ⟨x, y, u, v, hu, hv, ?_, hx.mono fun _ h => (Finset.mem_filter.mp h).2,
    hy.mono fun _ h => (Finset.mem_filter.mp h).2, hxu, hyv⟩
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  suffices P r - P l ≤ v - u + 0 by simpa
  apply le_of_tendsto_of_tendsto hX ((hyv.sub hxu).add hone)
  filter_upwards [hne] with n hn
  have hsub : X n ⊆ Finset.Icc (x n) (y n) := by
    intro z hz
    simp only [Finset.mem_Icc, x, y, dite_eq_left hn]
    exact ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have h : (X n).card + x n ≤ y n + 1 := by
    have hpos := Finset.card_pos.mpr hn
    omega
  rw [← sub_div, ← add_div]
  have h' : ((X n).card : ℝ) + x n ≤ y n + 1 := by exact_mod_cast h
  exact div_le_div_of_nonneg_right (by linarith only [h']) (Nat.cast_nonneg n)

/-- Translating by the first and last members makes two overlapping
gaps. Their union absorbs the whole mass of the upper interval. -/
private theorem seven_ramp_gaps (hP : StandingProfile U S P a)
    (hgap : P (39 / 64) ≤ P (37 / 64)) (hp : P (39 / 128) < P (21 / 64)) :
    P (21 / 64) - P (16 / 64) ≤ 3 / 128 := by
  obtain ⟨x, y, u, v, hu, hv, hdiff, hx, hy, hxu, hyv⟩ :=
    seven_ramp_span hP (by norm_num) (by norm_num) hp
  have hshift {z : ℕ → ℕ} {b : ℝ} (hz : ∀ᶠ n in U, z n ∈ S n)
      (hzb : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 b)) (hb : b ≤ 21 / 64) :
      P (39 / 64 - b) ≤ P (37 / 64 - b) := by
    have h := seven_ramp_image hP hz hzb (by norm_num : 0 < 1)
      (show 0 ≤ 37 / 64 - b by linarith) (show 37 / 64 - b ≤ 39 / 64 - b by linarith)
    simp only [Nat.cast_one, one_mul, sub_add_cancel] at h
    linarith
  have h₁ := hshift hx hxu (by linarith)
  have h₂ := hshift hy hyv hv
  have h₃ := profile_monotone hP.toIsProfile (show 37 / 64 - u ≤ 39 / 64 - v by linarith)
  have h₄ := profile_sub_le hP.toIsProfile (show 16 / 64 ≤ 37 / 64 - v by linarith)
  have h₅ := profile_sub_le hP.toIsProfile (show 39 / 64 - u ≤ 39 / 128 by linarith)
  linarith

/-- The reflected gap rules out the doubled interval about nineteen.
The quadruple and the translated triple bound the mass through ten. -/
private theorem seven_ramp_pullback (hP : StandingProfile U S P (1 / 8))
    (hgap : P (39 / 64) ≤ P (37 / 64)) :
    P (39 / 128) ≤ P (37 / 128) ∧ P (10 / 64) ≤ 5 / 256 := by
  have hzero : ∀ᶠ n in U, 0 ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h₀ : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) := by simp
  have h₂ := seven_ramp_image (x := fun _ => 0) hP hzero h₀ (by norm_num : 0 < 2)
    (by norm_num) (show 37 / 128 ≤ 39 / 128 by norm_num)
  have h₄ := seven_ramp_image (x := fun _ => 0) hP hzero h₀ (by norm_num : 0 < 4)
    (by norm_num) (show 37 / 256 ≤ 39 / 256 by norm_num)
  have hx := leastPositive_actualPeriod hP (by norm_num)
  have h₃ := seven_ramp_image hP hx.mem hP.scale (by norm_num : 0 < 3) (by norm_num)
    (show 39 / 256 ≤ 10 / 64 by norm_num)
  have hl := profile_monotone hP.toIsProfile (show 37 / 64 ≤ 149 / 256 by norm_num)
  have hr := profile_monotone hP.toIsProfile (show 19 / 32 ≤ 39 / 64 by norm_num)
  have hsub := profile_sub_le hP.toIsProfile (show 1 / 8 ≤ 37 / 256 by norm_num)
  have hz := profileZeroBelowScale U S P (1 / 8) hP.toIsProfile hP.scale (1 / 8) le_rfl
  norm_num at h₂ h₃ h₄ hsub ⊢
  constructor <;> linarith

/-- In units of 1/64, three pairs force the interval (25,27] full.
The reflected gaps then force incompatible bounds on the mass through sixteen. -/
theorem seven_ramp_64 (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    (hs : s = 27 / 64) (ha : a = 1 / 8) : False := by
  subst s a
  have hP := D.hP
  have hm := D.hm
  have hz := profileZeroBelowScale U S P (1 / 8) hP.toIsProfile hP.scale
  have hz₁ := hz (1 / 64) (by norm_num)
  have hz₃ := hz (3 / 64) (by norm_num)
  have hp₁ := hc (27 / 64) (9 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp₂ := hc (25 / 64) (11 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp₃ := hc (19 / 64) (17 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htop := profile_sub_le hP.toIsProfile (show 25 / 64 ≤ 27 / 64 by norm_num)
  norm_num [windowMass] at hp₁ hp₂ hp₃ hm htop
  have hfull : P (27 / 64) - P (25 / 64) = 27 / 64 - 25 / 64 := by linarith
  have h₁₄ := full_reflection hP (by norm_num) (by norm_num) (by norm_num) hfull hfull
  have hgap : P (39 / 64) ≤ P (37 / 64) := by
    have h := pairCountLimit U S P hP.toIsProfile hP.omits (25 / 64) (27 / 64)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    linarith
  obtain ⟨hdouble, h₁₀⟩ := seven_ramp_pullback hP hgap
  have hx := leastPositive_actualPeriod hP D.ha
  have h₂₁ := T3.hull_le hP hx.mem hP.scale 2 2 (by norm_num)
    (show 21 / 64 ≤ 27 / 64 by norm_num) (by norm_num)
  have h₁₈ := hc (18 / 64) (18 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsub := profile_sub_le hP.toIsProfile (show 18 / 64 ≤ 37 / 128 by norm_num)
  norm_num [windowMass] at h₁₈ h₂₁ hsub h₁₀
  have hmass : P (39 / 128) < P (21 / 64) := by linarith only [hm, h₂₁, hdouble, hsub, h₁₈, h₁₀]
  have h₁₆ := seven_ramp_gaps hP hgap hmass
  have h₂₇ := T3.windowMass_le_half hP D.ha (t := 27 / 64) (by norm_num)
  have h₂₀ := hc (20 / 64) (16 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁₉ := profile_monotone hP.toIsProfile (show 19 / 64 ≤ 20 / 64 by norm_num)
  have h₁₂ := profile_monotone hP.toIsProfile (show 12 / 64 ≤ 14 / 64 by norm_num)
  have hz₈ := hz (1 / 8) le_rfl
  norm_num [windowMass] at h₁₄ h₁₆ h₂₇ h₂₀ h₁₉ h₁₂
  linarith only [hm, h₁₀, h₁₂, h₁₄, h₁₆, h₁₉, h₂₀, h₂₁, h₂₇, hz₈]

end Erdos361.Reciprocal
