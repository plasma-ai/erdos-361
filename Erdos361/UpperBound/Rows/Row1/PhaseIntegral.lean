module

public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.UpperBound.General.PhaseRoundingLimit
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two low-scale phase integrals for Row 1 -/

@[expose] public section

open Filter MeasureTheory Set

namespace Erdos361.Row1

open Shared

/-- The scale separating the two short-scale integrals. -/
noncomputable def earlyEnd : ℝ := 65221 / 5150845

/-- The scale at which the short integral reaches its benchmark. -/
noncomputable def shortEnd : ℝ := 227911 / 10329634

/-- The pure strip, the fourfold pair and the doubled pair have disjoint integration ranges. -/
theorem short_phase_integral {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a r q c : ℝ} (hP : StandingProfile U S P a)
    (ha : 0 < a) (ha' : a ≤ shortEnd)
    (hstrip : ∀ t ∈ Icc a (79 / 280 - (1 + a) / 4), windowMass P a t ≤ a * r)
    (hquarter : ∀ t ∈ Icc (79 / 280 - (1 + a) / 4) ((1 + a) / 8),
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * q)
    (hhalf : ∀ t ∈ Icc ((1 + a) / 2 - 79 / 280) ((1 + a) / 4),
      windowMass P a t + windowMass P a ((1 + a) / 2 - t) ≤ a * c) :
    (∫ t in 0..(79 / 280), windowMass P a t / a) ≤
      (79 / 280 - (1 + a) / 4 - a) * r +
      ((1 + a) / 8 - (79 / 280 - (1 + a) / 4)) * q +
      ((1 + a) / 4 - ((1 + a) / 2 - 79 / 280)) * c := by
  let g (t : ℝ) := windowMass P a t / a
  let H : ℝ := (1 + a) / 4
  let s : ℝ := 79 / 280
  let v := 2 * H - s
  let η := s - H
  have ha'' : a ≤ 227911 / 10329634 := ha'
  have hη : a ≤ η := by dsimp [η, s, H]; linarith
  have hηH : η ≤ H / 2 := by dsimp [η, s, H]; linarith
  have hvH : v ≤ H := by dsimp [v, s, H]; linarith
  have hH' : H / 2 = (1 + a) / 8 := by dsimp [H]; ring
  have h2H : 2 * H = (1 + a) / 2 := by dsimp [H]; ring
  have hv' : v = (1 + a) / 2 - 79 / 280 := by dsimp [v, s, H]; ring
  have hg : Monotone g := fun _ _ h =>
    div_le_div_of_nonneg_right
      ((windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
        (leastPositive_actualPeriod hP ha)).1 h) ha.le
  have hgi {x y : ℝ} : IntervalIntegrable g volume x y := hg.intervalIntegrable
  have harea {m l u rate : ℝ} (hlu : l ≤ u) (hm : m - u = u)
      (hcap : ∀ t ∈ Icc l u, g t + g (m - t) ≤ rate) :
      (∫ t in l..(m - l), g t) ≤ (u - l) * rate := by
    have hanti : Antitone fun t => g (m - t) := fun _ _ h => hg (sub_le_sub_left h _)
    have hreflect : (∫ t in l..u, g (m - t)) = ∫ t in u..(m - l), g t := by
      rw [intervalIntegral.integral_comp_sub_left (fun t => g t), hm]
    have hle := intervalIntegral.integral_mono_on hlu
      (hgi.add hanti.intervalIntegrable) intervalIntegrable_const hcap
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hgi hanti.intervalIntegrable, hreflect,
      intervalIntegral.integral_add_adjacent_intervals hgi hgi] at hle
    exact hle
  have hzero (t : ℝ) (ht : t ≤ a) : g t = 0 := by
    have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
    simp only [g, windowMass, hz t ht, hz (t - a) (by linarith), sub_zero, zero_div]
  have hbefore : (∫ t in 0..a, g t) ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on ha.le hgi intervalIntegrable_const
      (fun t ht => (hzero t ht.2).le)
    simpa using hle
  have hfirst : (∫ t in a..η, g t) ≤ (η - a) * r := by
    have hcap (t : ℝ) (ht : t ∈ Icc a η) : g t ≤ r := by
      change windowMass P a t / a ≤ r
      rw [div_le_iff₀ ha, mul_comm r a]
      exact hstrip t ht
    have hle := intervalIntegral.integral_mono_on hη hgi intervalIntegrable_const hcap
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hsecond : (∫ t in η..v, g t) ≤ (H / 2 - η) * q := by
    have h := harea (m := H) hηH (by ring) (rate := q) fun t ht => by
      show windowMass P a t / a + windowMass P a (H - t) / a ≤ q
      rw [← add_div, div_le_iff₀ ha, mul_comm q a]
      exact hquarter t ⟨ht.1, ht.2.trans_eq hH'⟩
    rwa [show H - η = v by dsimp [v, η]; ring] at h
  have hthird : (∫ t in v..s, g t) ≤ (H - v) * c := by
    have h := harea (m := 2 * H) hvH (by ring) (rate := c) fun t ht => by
      show windowMass P a t / a + windowMass P a (2 * H - t) / a ≤ c
      rw [← add_div, div_le_iff₀ ha, mul_comm c a, h2H]
      exact hhalf t ⟨hv'.ge.trans ht.1, ht.2⟩
    rwa [show 2 * H - v = s by dsimp [v]; ring] at h
  change (∫ t in 0..s, g t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := v) hgi hgi,
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := η) (c := v) hgi hgi,
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := η) hgi hgi]
  exact (add_le_add (add_le_add (add_le_add hbefore hfirst) hsecond) hthird).trans_eq
    (by dsimp [v, H, η, s]; ring)

/-- The terminal rounding fee is bounded by the quadratic at a phase cap `q`. -/
theorem prefix_le_phase_integral_add_fee {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a q : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hq : windowMass P a (79 / 280) ≤ q * a) (hq₁ : q ≤ 1 / 2) :
    P (79 / 280) ≤ (∫ t in 0..(79 / 280), windowMass P a t / a) + a * (q - q ^ 2 / 2) := by
  have h := standingProfile_phaseRounding hP ha (by norm_num) (by norm_num)
    ((div_le_iff₀ ha).mpr hq) hq₁
  have hnonneg : 0 ≤ Int.fract ((2 * (79 / 280 : ℝ) - 1) / a) / 2 *
      max 0 (q - Int.fract ((2 * (79 / 280 : ℝ) - 1) / a) / 2) :=
    mul_nonneg (div_nonneg (Int.fract_nonneg _) (by norm_num)) (le_max_left _ _)
  unfold phaseRounding at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hnonneg) ha.le))

/-- Range 1 arithmetic, at a positive scale, once the three strip rates and top rate hold. -/
theorem profile_le_early_of_phase_caps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (ha' : a ≤ earlyEnd)
    (hstrip : ∀ t ∈ Icc a (79 / 280 - (1 + a) / 4), windowMass P a t ≤ a * (1 / 8))
    (hquarter : ∀ t ∈ Icc (79 / 280 - (1 + a) / 4) ((1 + a) / 8),
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (2 / 7))
    (hhalf : ∀ t ∈ Icc ((1 + a) / 2 - 79 / 280) ((1 + a) / 4),
      windowMass P a t + windowMass P a ((1 + a) / 2 - t) ≤ a * (5 / 9))
    (htop : windowMass P a (79 / 280) ≤ (3 / 8) * a) : P (79 / 280) ≤ 1 / 20 := by
  have hI := short_phase_integral hP ha (ha'.trans (by norm_num [earlyEnd, shortEnd]))
    hstrip hquarter hhalf
  have hfee := prefix_le_phase_integral_add_fee hP ha htop (by norm_num)
  unfold earlyEnd at ha'
  norm_num at hfee hI
  linarith only [hfee, hI, ha.le, ha']

/-- Range 2 arithmetic after the stronger strip and top rates have been established. -/
theorem profile_le_short_of_phase_caps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (ha' : a ≤ shortEnd)
    (hstrip : ∀ t ∈ Icc a (79 / 280 - (1 + a) / 4), windowMass P a t ≤ a * (1 / 16))
    (hquarter : ∀ t ∈ Icc (79 / 280 - (1 + a) / 4) ((1 + a) / 8),
      windowMass P a t + windowMass P a ((1 + a) / 4 - t) ≤ a * (2 / 7))
    (hhalf : ∀ t ∈ Icc ((1 + a) / 2 - 79 / 280) ((1 + a) / 4),
      windowMass P a t + windowMass P a ((1 + a) / 2 - t) ≤ a * (6 / 11))
    (htop : windowMass P a (79 / 280) ≤ (10 / 29) * a) : P (79 / 280) ≤ 1 / 20 := by
  have hI := short_phase_integral hP ha ha' hstrip hquarter hhalf
  have hfee := prefix_le_phase_integral_add_fee hP ha htop (by norm_num)
  unfold shortEnd at ha'
  norm_num at hfee hI
  linarith only [hfee, hI, ha']

end Erdos361.Row1
