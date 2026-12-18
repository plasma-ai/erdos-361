module

public import Erdos361.UpperBound.Rows.Row19.Paired
import Erdos361.UpperBound.Anchors.LiteralConductorChecked
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Rows.Row19.TopRank
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! # Refined short cells for row 19

For `5/22 ≤ s ≤ 19/80` and minimum scales from `23/625` through `(11 s + 11/20)/81` the
profile at `s` lies below the ramp. Here `η = (1 + a)/4 - s ≤ a`, so the phase integral is the
reflected pair integral on `[η, (1 + a)/8]`, and the `3/11` paired cap of `Paired.lean` holds
through `a ≤ 1/25`. If the top quotient order stays bounded, the fee is `3a/22` and the
constant cap leaves the ramp short by `3/1100`. Otherwise the top window carries at most
`a/4`: the pair sum is at most `1/4` on `[η, a]`, where the short window is empty, and at most
`1/4 + (t - a)/a` on `[a, 45a/44]` by packing above the least element. With the fee `7a/32`
the total is `s/4 - 5/176 + 81a/484`, which is the ramp at the upper scale. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361.Row19

/-- **Reflected pair integral.** When `η = (1 + a)/4 - s` lies in `[0, a]`, the phase integral
at `s` is the integral of the paired window masses on `[η, (1 + a)/8]`. -/
theorem integral_eq_pairs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hη : 0 ≤ quarterBudget a - s)
    (hηa : quarterBudget a - s ≤ a) :
    (∫ t in 0..s, windowMass P a t / a) = ∫ t in (quarterBudget a - s)..(quarterBudget a / 2),
      (windowMass P a t / a + windowMass P a (quarterBudget a - t) / a) := by
  let g (t : ℝ) := windowMass P a t / a
  let H := quarterBudget a
  have hwindow := Shared.windowMassBounds U S P (fun n => leastPositive (S n)) a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)
  have hg : Monotone g := fun _ _ h => div_le_div_of_nonneg_right (hwindow.1 h) ha.le
  have hgH : Antitone fun t => g (H - t) := fun _ _ h => hg (sub_le_sub_left h _)
  have hgi {x y : ℝ} : IntervalIntegrable g volume x y := hg.intervalIntegrable
  have hzero : (∫ t in 0..(H - s), g t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hη] at ht
    have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    simp only [g, windowMass, hz t (ht.2.trans hηa), hz (t - a) (by linarith [ht.2]), sub_zero,
      zero_div]
  have hreflect : (∫ t in (H - s)..(H / 2), g (H - t)) = ∫ t in (H / 2)..s, g t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => g t), sub_sub_cancel,
      show H - H / 2 = H / 2 by ring]
  change (∫ t in 0..s, g t) = ∫ t in (H - s)..(H / 2), (g t + g (H - t))
  rw [intervalIntegral.integral_add hgi hgH.intervalIntegrable, hreflect,
    ← intervalIntegral.integral_add_adjacent_intervals (b := H - s) hgi hgi, hzero, zero_add,
    intervalIntegral.integral_add_adjacent_intervals hgi hgi]

/-- **Top cap at unbounded order.** If no bounded order carries the fourfold top projection
along `U`, the window mass at `s` is at most `a/4`. -/
theorem windowMass_le_quarter_of_unbounded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hs : 0 ≤ s) (hbudget : 4 * s < 1 + a)
    (hTop : ¬ ∃ M : ℕ, ∀ᶠ n in U, ∃ e : ℕ, 0 < e ∧ e ∣ leastPositive (S n) ∧ e ≤ M ∧
      11 * ((rowResidues (S n) (leastPositive (S n)) ⌊s * n⌋₊).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)).card ≤ 3 * e) :
    windowMass P a s ≤ a * (1 / 4) := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hb : ∀ᶠ n in U, 4 * s - 1 < (x n : ℝ) / n :=
    hx.tendsto.eventually (lt_mem_nhds (show 4 * s - 1 < a by linarith))
  have hTs : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  have hcap (M : ℕ) : windowMass P a s ≤ a * (1 / 4 + 1 / 4 * (1 / ((M : ℝ) + 1))) := by
    have hnot : ∀ᶠ n in U, ¬ ∃ e : ℕ, 0 < e ∧ e ∣ x n ∧ e ≤ M + 1 ∧
        11 * ((rowResidues (S n) (x n) ⌊s * n⌋₊).image
          (ZMod.cast : ZMod (x n) → ZMod e)).card ≤ 3 * e :=
      Ultrafilter.eventually_not.mpr fun h => hTop ⟨M + 1, h⟩
    refine le_of_tendsto_of_tendsto
      (Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx _ s hTs)
      (hx.tendsto.mul_const _) ?_
    filter_upwards [hnot, hP.le_atTop (eventually_gt_atTop 0), hx.mem, hx₀, hP.omits, h420, hb]
      with n hn hn₀ hxS hx0 hmiss hdiv hb'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hstrict := (lt_div_iff₀ hn').mp hb'
    have hfloor := Nat.floor_le (show 0 ≤ s * n by positivity)
    have hbudget' : 4 * ⌊s * n⌋₊ < n + x n := by
      exact_mod_cast (show 4 * (⌊s * n⌋₊ : ℝ) < n + x n by linarith only [hstrict, hfloor])
    obtain ⟨e, he, hex, -, hcapE, hrank, hcount⟩ :=
      fourfoldWindowTopRank (E := ⌊s * n⌋₊) hxS hx0 hmiss hdiv (by omega)
    let A := (rowResidues (S n) (x n) ⌊s * n⌋₊).image (ZMod.cast : ZMod (x n) → ZMod e)
    change A.card ≤ fourfoldTopRankCap e at hcapE
    change (rowResidues (S n) (x n) ⌊s * n⌋₊).card ≤ A.card * (x n / e) at hcount
    have hem : M + 1 < e := by
      by_contra h
      exact hn ⟨e, he, hex, by omega, hrank⟩
    have h4 : 4 * A.card ≤ e + 1 := by
      unfold fourfoldTopRankCap at hcapE
      omega
    have hN : 4 * (rowResidues (S n) (x n) ⌊s * n⌋₊).card * e ≤ (e + 1) * x n := by
      calc 4 * (rowResidues (S n) (x n) ⌊s * n⌋₊).card * e
          ≤ 4 * (A.card * (x n / e)) * e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)
        _ = 4 * A.card * x n := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.div_mul_cancel hex, Nat.mul_assoc]
        _ ≤ (e + 1) * x n := Nat.mul_le_mul_right _ h4
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
    have hMe : (M : ℝ) + 1 ≤ e := by exact_mod_cast hem.le
    have hNr : 4 * ((rowResidues (S n) (x n) ⌊s * n⌋₊).card : ℝ) * e ≤ (e + 1) * x n := by
      exact_mod_cast hN
    rw [div_le_iff₀ hn', div_mul_eq_mul_div, div_mul_cancel₀ _ hn'.ne']
    calc ((rowResidues (S n) (x n) ⌊s * n⌋₊).card : ℝ)
        ≤ x n * (1 / 4 + 1 / 4 * (1 / (e : ℝ))) := by
          rw [show (x n : ℝ) * (1 / 4 + 1 / 4 * (1 / (e : ℝ))) = (e + 1) * x n / (4 * e) by
            field_simp, le_div_iff₀ (by positivity)]
          linarith only [hNr]
      _ ≤ x n * (1 / 4 + 1 / 4 * (1 / ((M : ℝ) + 1))) := by
          gcongr
  have hlim : Tendsto (fun M : ℕ => a * (1 / 4 + 1 / 4 * (1 / ((M : ℝ) + 1)))) atTop
      (𝓝 (a * (1 / 4 + 1 / 4 * 0))) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4)).const_add (1 / 4)).const_mul a
  have h := ge_of_tendsto' hlim hcap
  rwa [mul_zero, add_zero] at h

/-- **At a scale.** Under the guards, the profile lies below the ramp on the refined short
cells. -/
theorem profile_le_refined {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 23 / 625 ≤ a)
    (ha' : a ≤ (11 * s + 11 / 20) / 81) (hs : 5 / 22 ≤ s) (hs' : s ≤ 19 / 80)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False)
    (hliteral : ∀ e ∈ ({18, 25, 27} : Finset ℕ), LabelTail U S e 0 (7 / 30) → False) :
    P s ≤ ramp s := by
  by_contra! hexcess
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
    have h := windowMass_le_threeEleven hP h420 (by linarith) ha₁ (by linarith) hs' ht.1 ht.2
      hguard hliteral hexcess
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
    unfold ramp at hexcess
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
    have hab : a ≤ b := by linarith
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
    have h₂ := intervalIntegral.integral_mono_on hab hFi (hlin.intervalIntegrable a b)
      fun t ht => by
        change g t + g (H - t) ≤ (t - a) / a + 1 / 4
        have hHt : H - t ≤ s := by linarith [ht.1]
        linarith [hga t ht.1, (hg hHt).trans hgs]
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
    unfold ramp at hexcess
    linarith

/-- Row 19 on the refined short cells: cutoffs `5/22` to `19/80` and minimum scales
`23/625` through `(11 s + 11/20)/81`. -/
theorem scaled_refined {s : ℝ} (hs : 5 / 22 ≤ s) (hs' : s ≤ 19 / 80) :
    ScaledPrefixBound 420 s (ramp s) ledgerStart ((11 * s + 11 / 20) / 81) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hs₀ : 2 / 9 ≤ s := by linarith
  have hguard (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4)
      (htail : LabelTail U S e 0 C) : False :=
    (not_le.mpr hexcess) (profile_le_ramp_of_tail hP h420 hs₀ hs' he hC htail)
  have hliteral (e : ℕ) (he : e ∈ ({18, 25, 27} : Finset ℕ))
      (htail : LabelTail U S e 0 (7 / 30)) : False := by
    have hceil : Anchors.literalCeiling e = 7 / 30 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      unfold Anchors.literalCeiling Certificates.LiteralConductor.literalCeilingQ
      rcases he with rfl | rfl | rfl <;> norm_num
    have h := Anchors.literalConductor_le_max (s := s) hP h420
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; omega) (hceil ▸ htail)
    refine (not_le.mpr hexcess) (h.trans (max_le ?_ ?_)) <;>
      · unfold ramp
        linarith
  unfold ledgerStart at ha
  linarith [profile_le_refined hP h420 ha ha' hs hs' hguard hliteral]

end Erdos361.Row19
