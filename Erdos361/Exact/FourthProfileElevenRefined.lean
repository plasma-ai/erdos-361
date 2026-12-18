module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourthProfileElevenSmall
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Refined
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Strict comparison on the refined order-eleven cells -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361.Reciprocal

open Row19 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Equality in the top fee forces the first three quarters of the
last window to have zero mass. -/
private theorem fourth_eleven_refined_gap (hP : StandingProfile U S P a) (ha : 0 < a)
    (htop : windowMass P a s ≤ a * (1 / 4))
    (hfee : (∫ t in 0..s, windowMass P a t / a) + 7 * a / 32 ≤ P s) :
    P (s - a / 4) ≤ P (s - a) := by
  have hc := (profileMonotoneLipschitz U S P hP.toIsProfile).2.1.continuous
  have hi {u v : ℝ} : IntervalIntegrable P volume u v := hc.intervalIntegrable _ _
  -- The integral of the window mass telescopes to the final window.
  have hzero : (∫ t in (0 - a)..0, P t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le (by linarith : 0 - a ≤ 0)] at ht
    exact profile_of_nonpos hP.toIsProfile ht.2
  have hI : (∫ t in 0..s, windowMass P a t / a) * a = ∫ t in (s - a)..s, P t := by
    have hc' : Continuous fun t => P (t - a) := hc.comp (continuous_id.sub continuous_const)
    unfold windowMass
    rw [intervalIntegral.integral_div, div_mul_cancel₀ _ ha.ne',
      intervalIntegral.integral_sub hi (hc'.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right P,
      ← intervalIntegral.integral_add_adjacent_intervals (a := 0 - a) (b := 0) hi hi,
      hzero, zero_add, ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s - a)
        (c := s) hi hi, add_sub_cancel_left]
  by_contra! h
  have h₁ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => P (s - a)) (g := P) (show s - a < s - a / 4 by linarith)
    continuous_const.continuousOn hc.continuousOn
    (fun t ht => profile_monotone hP.toIsProfile ht.1.le)
    ⟨s - a / 4, right_mem_Icc.mpr (by linarith), h⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  have hlin : Continuous fun t : ℝ => t - (s - P s) := continuous_id.sub continuous_const
  have h₂ := intervalIntegral.integral_mono_on (show s - a / 4 ≤ s by linarith)
    (hlin.intervalIntegrable _ _) hi fun t ht => by
      linarith only [profile_sub_le hP.toIsProfile ht.2]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t), integral_id] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s - a / 4) hi hi] at hI
  unfold windowMass at htop
  linarith only [hI, h₁, h₂, mul_le_mul_of_nonneg_right hfee ha.le,
    mul_le_mul_of_nonneg_right htop ha.le]

/-- Four copies of a greatest member translate the full first interval
to an interval ending at five times its upper endpoint. -/
private theorem fourth_eleven_refined_translate (hP : StandingProfile U S P a)
    {b : ℝ} (ha : 0 < a) (hab : a < b) (hb : P b = b - a) (hl : s - a < 5 * b)
    (hu : 5 * b ≤ s - a / 4) : P (s - a) < P (s - a / 4) := by
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  obtain ⟨y, c, hac, hcb, hPc, hy, -, hmem⟩ :=
    exists_prefixTop hP (by linarith only [ha, hab]) (show 0 < P b by linarith only [hb, hab])
  have hc : c = b := by linarith [profile_sub_le hP.toIsProfile hac, hz a le_rfl]
  subst c
  have hperiod : IsActualPeriod U S (fun n => 4 * y n) (4 * b) := by
    refine ⟨?_, ?_, by linarith⟩
    · filter_upwards [hmem] with n hn
      simpa only [smul_eq_mul] using (S n).nsmul_mem (mem_prefixMembers.mp hn.2.1).2 4
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hy.const_mul 4
  have hshift := (windowMassBounds U S P _ _ hP.toIsProfile hperiod).1 hl.le
  unfold windowMass at hshift
  rw [show 5 * b - 4 * b = b by ring] at hshift
  have hsmall : P (s - a - 4 * b) < P b := by
    rcases le_total (s - a - 4 * b) a with h | h
    · linarith [hz _ h]
    · linarith [profile_sub_le hP.toIsProfile h, hz a le_rfl]
  linarith only [hshift, hsmall, profile_monotone hP.toIsProfile hu]

/-- Strictness on the refined cells, including the sloping upper edge. -/
theorem fourth_eleven_refined (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : 23 / 625 ≤ a)
    (hu : a ≤ (11 * s + 11 / 20) / 81) (hl : 5 / 22 ≤ s) (hr : s ≤ 19 / 80) :
    P s < (3 * s - 3 / 10) / 11 := by
  by_contra! hm
  have h420 := hS.mono fun _ h => h.1
  have ha₀ : 0 < a := by linarith
  have ha₁ : a ≤ 1 / 25 := by linarith
  set H := quarterBudget a with hHq
  have hH : H = (1 + a) / 4 := rfl
  have hQ : quarterBudget a = (1 + a) / 4 := rfl
  let g (t : ℝ) := windowMass P a t / a
  let F (t : ℝ) := g t + g (H - t)
  have hwindow := Shared.windowMassBounds U S P (fun n => leastPositive (S n)) a hP.toIsProfile
    (leastPositive_actualPeriod hP ha₀)
  have hg : Monotone g := fun _ _ h => div_le_div_of_nonneg_right (hwindow.1 h) ha₀.le
  have hgH : Antitone fun t => g (H - t) := fun _ _ h => hg (sub_le_sub_left h _)
  have hFi {x y : ℝ} : IntervalIntegrable F volume x y :=
    hg.intervalIntegrable.add hgH.intervalIntegrable
  have hci {c x y : ℝ} : IntervalIntegrable (fun _ => c) volume x y := intervalIntegrable_const
  have hpair (t : ℝ) (ht : t ∈ Icc (H - s) (H / 2)) : F t ≤ 3 / 11 := by
    have h := fourth_eleven_paired hP h420 (by linarith only [ha]) ha₁ (by linarith only [hl])
      hr ht.1 ht.2 hm
    change windowMass P a t / a + windowMass P a (H - t) / a ≤ 3 / 11
    rw [← add_div, div_le_iff₀ ha₀]
    linarith
  have hsplit := integral_eq_pairs (s := s) hP ha₀ (by linarith) (by linarith)
  change (∫ t in 0..s, g t) = ∫ t in (H - s)..(H / 2), F t at hsplit
  by_cases hTop : ∃ M : ℕ, ∀ᶠ n in U, ∃ e : ℕ, 0 < e ∧ e ∣ leastPositive (S n) ∧ e ≤ M ∧
      11 * ((rowResidues (S n) (leastPositive (S n)) ⌊s * n⌋₊).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)).card ≤ 3 * e
  · obtain ⟨M, hM⟩ := hTop
    have hfee := standingProfile_phaseFee_of_boundedTopRank hP ha₀ (by linarith) M hM
    have hI := intervalIntegral.integral_mono_on (show H - s ≤ H / 2 by linarith) hFi
      hci hpair
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    change P s ≤ (∫ t in 0..s, g t) + 3 * a / 22 at hfee
    linarith
  · have htop := windowMass_le_quarter_of_unbounded hP h420 ha₀ (by linarith) (by linarith) hTop
    have hfee := standingProfile_fourfoldPhaseFee (s := s) hP ha₀ (by linarith) h420
      (by linarith)
    change P s ≤ (∫ t in 0..s, g t) + 7 * a / 32 at hfee
    have hgs : g s ≤ 1 / 4 := by
      change windowMass P a s / a ≤ 1 / 4
      rw [div_le_iff₀ ha₀]
      linarith
    have hga (t : ℝ) (ht : a ≤ t) : g t ≤ (t - a) / a := by
      have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      have h₀ : windowMass P a a = 0 := by
        simp only [windowMass, hz a le_rfl, hz (a - a) (by linarith), sub_zero]
      have h := hwindow.2.1 a t ht
      rw [h₀, sub_zero] at h
      exact div_le_div_of_nonneg_right h ha₀.le
    let b := 45 * a / 44
    have hb : b = 45 * a / 44 := rfl
    have hηa : H - s ≤ a := by linarith
    have hab : a < b := by linarith
    have hbH : b ≤ H / 2 := by linarith
    have h₁ := intervalIntegral.integral_mono_on hηa hFi (hci (c := 1 / 4)) fun t ht => by
      have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      have hgt : g t = 0 := by
        simp only [g, windowMass, hz t ht.2, hz (t - a) (by linarith [ht.2]), sub_zero,
          zero_div]
      change g t + g (H - t) ≤ 1 / 4
      rw [hgt, zero_add]
      exact (hg (by linarith [ht.1])).trans hgs
    have hlin : Continuous fun t : ℝ => (t - a) / a + 1 / 4 :=
      ((continuous_id.sub continuous_const).div_const a).add continuous_const
    have hupper (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ (t - a) / a + 1 / 4 :=
      add_le_add (hga t ht.1) ((hg (by linarith [ht.1] : H - t ≤ s)).trans hgs)
    have h₂ := intervalIntegral.integral_mono_on hab.le hFi (hlin.intervalIntegrable a b) hupper
    have h₃ := intervalIntegral.integral_mono_on hbH hFi (hci (c := 3 / 11))
      fun t ht => hpair t ⟨by linarith [ht.1], ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₃
    have hlinI : (∫ t in a..b, ((t - a) / a + 1 / 4)) = a / 3872 + a / 44 * (1 / 4) := by
      have hc : Continuous fun t : ℝ => (t - a) / a :=
        (continuous_id.sub continuous_const).div_const a
      rw [intervalIntegral.integral_add (hc.intervalIntegrable a b) intervalIntegrable_const,
        intervalIntegral.integral_comp_sub_right (fun t => t / a), intervalIntegral.integral_div,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    rw [hlinI] at h₂
    have hcut : (∫ t in (H - s)..(H / 2), F t) =
        (∫ t in (H - s)..a, F t) + (∫ t in a..b, F t) + ∫ t in b..(H / 2), F t := by
      rw [intervalIntegral.integral_add_adjacent_intervals hFi hFi,
        intervalIntegral.integral_add_adjacent_intervals hFi hFi]
    -- Only the upper edge can attain the benchmark.
    have hedge : 81 * a = 11 * s + 11 / 20 := by
      linarith only [hm, hfee, hu, hH, hb, h₁, h₂, h₃, hcut, hsplit]
    have hgap := fourth_eleven_refined_gap hP ha₀ htop (by
      change (∫ t in 0..s, g t) + 7 * a / 32 ≤ P s
      linarith only [hm, hu, hH, hb, h₁, h₂, h₃, hcut, hsplit])
    -- Equality at the right endpoint of the linear bound fills the first interval.
    have hfull : P b = b - a := by
      have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      refine le_antisymm (by linarith only [profile_sub_le hP.toIsProfile hab.le, hz a le_rfl]) ?_
      by_contra! hlt
      have hc := (profileMonotoneLipschitz U S P hP.toIsProfile).2.1.continuous
      have hgc : Continuous g :=
        (hc.sub (hc.comp (continuous_id.sub continuous_const))).div_const a
      have hFc : Continuous F := hgc.add (hgc.comp (continuous_const.sub continuous_id))
      have hgb : g b < (b - a) / a := by
        unfold g windowMass
        rw [hz (b - a) (by linarith only [hb, ha₀]), sub_zero]
        exact div_lt_div_of_pos_right hlt ha₀
      have hstrict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hab hFc.continuousOn hlin.continuousOn (fun t ht => hupper t ⟨ht.1.le, ht.2⟩)
        ⟨b, right_mem_Icc.mpr hab.le,
          add_lt_add_of_lt_of_le hgb ((hg (by linarith : H - b ≤ s)).trans hgs)⟩
      rw [hlinI] at hstrict
      linarith only [hm, hfee, hu, hH, hb, h₁, hstrict, h₃, hcut, hsplit]
    exact hgap.not_gt (fourth_eleven_refined_translate hP ha₀ hab hfull
      (by linarith only [hedge, hr, hb]) (by linarith only [ha₁, hl, hb]))

end Erdos361.Reciprocal
