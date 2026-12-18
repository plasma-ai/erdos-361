module

public import Erdos361.UpperBound.Rows.Row19.Strips
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Deletion
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Row 19 at minimum scales through `1/50`

The phase integral splits at `η = (1 + a)/4 - s` and `(1 + a)/8`. The initial strip carries
at most `1/16` beyond the scale, and reflection pairs the rest under the cap `8/27`. With the
fourfold fee this leaves the ramp short by `73/777600`. At scale zero, deletion passes to a
positive scale below that margin; tails of the deleted profile are tails of the original, so
the guards still apply to the original excess. -/

@[expose] public section

open Filter MeasureTheory Set

namespace Erdos361.Row19

/-- Tails of smaller submonoids are tails of the larger ones. -/
theorem labelTail_of_le {l : Filter ℕ} {S S' : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {C : ℝ} (hS : ∀ n, S' n ≤ S n) (h : LabelTail l S' e c C) : LabelTail l S e c C := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz hzC
  exact hS n (hn z hz hzC)

/-- **Phase integral.** With the window mass at most `a/16` on the initial strip and the paired
window masses at most `a θ`, the phase integral at `s` lies below the strip and paired-cap
envelope. -/
theorem integral_le_envelope {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s θ : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (ha' : a ≤ 1 / 27)
    (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (hstrip : ∀ t ∈ Icc a (quarterBudget a - s), windowMass P a t ≤ a / 16)
    (hpair : ∀ t ∈ Icc (quarterBudget a - s) (quarterBudget a / 2),
      windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * θ) :
    (∫ t in 0..s, windowMass P a t / a) ≤
      max 0 (quarterBudget a - s - a) / 16 + θ * (s - quarterBudget a / 2) := by
  let g (t : ℝ) := windowMass P a t / a
  let H := quarterBudget a
  have hwindow := Shared.windowMassBounds U S P (fun n => leastPositive (S n)) a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)
  have hg : Monotone g := fun _ _ h => div_le_div_of_nonneg_right (hwindow.1 h) ha.le
  have hgH : Antitone fun t => g (H - t) := fun _ _ h => hg (sub_le_sub_left h _)
  have hgi {x y : ℝ} : IntervalIntegrable g volume x y := hg.intervalIntegrable
  have hci {c x y : ℝ} : IntervalIntegrable (fun _ => c) volume x y := intervalIntegrable_const
  have hb := smallEnvelope_budgets hs hs' ha.le ha'
  have hzero (t : ℝ) (ht : t ≤ a) : g t = 0 := by
    have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    simp only [g, windowMass, hz t ht, hz (t - a) (by linarith), sub_zero, zero_div]
  have hstrip' (t : ℝ) (ht : t ∈ Icc a (H - s)) : g t ≤ 1 / 16 := by
    have h := hstrip t ht
    rw [div_le_iff₀ ha]
    linarith
  have hpair' (t : ℝ) (ht : t ∈ Icc (H - s) (H / 2)) : g t + g (H - t) ≤ θ := by
    have h := hpair t ht
    rw [← add_div, div_le_iff₀ ha]
    linarith
  have hfirst : (∫ t in 0..(H - s), g t) ≤ max 0 (H - s - a) / 16 := by
    rcases le_total (H - s) a with hη | hη
    · have h := intervalIntegral.integral_mono_on hb.1.le hgi
        hci fun t ht => (hzero t (ht.2.trans hη)).le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h
      exact h.trans (div_nonneg (le_max_left _ _) (by norm_num))
    · have h₁ := intervalIntegral.integral_mono_on ha.le hgi
        hci fun t ht => (hzero t ht.2).le
      have h₂ := intervalIntegral.integral_mono_on hη hgi
        hci hstrip'
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h₁
      rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) hgi hgi,
        max_eq_right (by linarith)]
      linarith
  have hreflect : (∫ t in (H - s)..(H / 2), g (H - t)) = ∫ t in (H / 2)..s, g t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => g t), sub_sub_cancel,
      show H - H / 2 = H / 2 by ring]
  have hsecond := intervalIntegral.integral_mono_on hb.2.1.le
    (hgi.add hgH.intervalIntegrable) hci hpair'
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hgi hgH.intervalIntegrable, hreflect] at hsecond
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := H - s) hgi
      hgi,
    ← intervalIntegral.integral_add_adjacent_intervals (a := H - s) (b := H / 2)
      hgi hgi]
  linarith

/-- **At a positive scale.** Under the guards, the profile lies below the ramp by the margin
`73/777600`. -/
theorem profile_le_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (ha' : a ≤ 1 / 50)
    (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False) :
    P s ≤ ramp s - 73 / 777600 := by
  have hfee := standingProfile_fourfoldPhaseFee hP ha (by linarith) h420 (by linarith)
  have hint := integral_le_envelope (θ := 8 / 27) hP ha (ha'.trans (by norm_num)) hs hs'
    (fun t ht => windowMass_le_strip hP h420 ha (ha'.trans (by norm_num)) hs hs'
      (ha.le.trans ht.1) ht.2 hguard)
    (fun t ht => windowMass_le_paired hP h420 ha ha' hs hs' ht.1 ht.2 hguard)
  have henv := smallEnvelope_le_ramp hs hs' ha'
  unfold shortEnvelope at henv
  linarith

/-- Row 19 at minimum scales through `1/50`, including the vanishing minimum. -/
theorem scaled_small {s : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) :
    ScaledPrefixBound 420 s (ramp s) 0 (1 / 50) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS ha _ ha' hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hguard (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4)
      (htail : LabelTail U S e 0 C) : False :=
    (not_le.mpr hexcess) (profile_le_ramp_of_tail hP h420 hs hs' he hC htail)
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨S', P', hP', -, hsub, hmass⟩ := exists_deletedSubprofile hP (hS.mono fun _ h => h.2)
      (by norm_num : (0 : ℝ) < 1 / 777600)
    have h := profile_le_small hP' h420 (by norm_num) (by norm_num) hs hs'
      fun e he C hC htail => hguard e he C hC (labelTail_of_le hsub htail)
    linarith [hmass s]
  · linarith [profile_le_small hP h420 ha ha' hs hs' hguard]

end Erdos361.Row19
