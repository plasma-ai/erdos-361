module

public import Erdos361.UpperBound.Rows.Row20.QuarterExterior
public import Erdos361.UpperBound.Rows.Row20.FourSlotParity

import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Translated receivers in the second middle exterior strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared T6

private theorem prefix_le_of_no_above {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u v : ℝ} (hP : StandingProfile U F P a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbound : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (z : ℝ) ≤ u * n → (z : ℝ) ≤ v * n) :
    P u ≤ P v := by
  classical
  have hcut (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht))
  apply le_of_tendsto_of_tendsto
    (profileAlongCutoffs U F P hP.toIsProfile _ _ (hcut u hu))
    (profileAlongCutoffs U F P hP.toIsProfile _ _ (hcut v hv))
  filter_upwards [hbound] with n hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  unfold semigroupPrefixCard
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzI, hzF⟩ := Finset.mem_filter.mp hz
  obtain ⟨hz₀, hzU⟩ := Finset.mem_Icc.mp hzI
  have hzn := (Nat.cast_le.mpr hzU).trans (Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg n)))
  have hV := Nat.le_floor (hn z hz₀ hzF hzn)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz₀, hV⟩, hzF⟩

private theorem step_one_zero {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {a t p : ℝ}
    (D : DonorGeometry U F a t p) (hd : D.step = 1) (z : ZMod D.step) : z = 0 := by
  have : NeZero D.step := ⟨by rw [hd]; decide⟩
  have hv : z.val < 1 := z.val_lt.trans_le hd.le
  have hz : z.val = 0 := by omega
  simpa only [hz, Nat.cast_zero] using (ZMod.natCast_zmod_val z).symm

private theorem quarter_unit_cap {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U F P a) (hal : 71 / 560 ≤ a) (har : a ≤ 9 / 65)
    (hZ : P (quarterCutoff a) - P (quarterCutoff a - a) ≤ a / 4)
    (hpUpper : P (quarterCutoff a - a) ≤ 1 / 7 - a)
    (D : DonorGeometry U F a (quarterCutoff a - a) (P (quarterCutoff a - a)))
    (hd : D.step = 1) (hk : D.parameter = 1) (hpf : quarterDonorFloor a < P (quarterCutoff a - a))
    (hneed : benchmark < 1 / 7 - 3 * a / 4 + quarterShell a) : P anchor ≤ benchmark := by
  let t := quarterCutoff a
  let p := P (t - a)
  let p₀ := quarterDonorFloor a
  let p₁ := (p₀ + 3 * p) / 4
  let w := D.span
  change p₀ < p at hpf
  change P t - p ≤ a / 4 at hZ
  change p ≤ 1 / 7 - a at hpUpper
  have hp₁ : p₁ < p := by dsimp [p₁]; linarith only [hpf]
  have hw : p ≤ w := by simpa [hd, hk, w, p, t] using D.packing.1
  have hwHi : w ≤ t - 2 * a := by
    have h := D.packing.2.2
    change w ≤ t - a - a at h
    linarith only [h]
  obtain ⟨hL7, hL3, hcap⟩ := quarter_unit_checks hal har hneed
  have hL7' : 7 * a + 2 * w - 2 * p < 1 := by
    dsimp [t, quarterCutoff] at hwHi
    linarith only [hL7, hwHi, hpf]
  have hcompat : ∀ᶠ n : ℕ in U, (n : ZMod D.step) = ((7 + 0 + 0 : ℕ) : ZMod D.step) * D.residue :=
    Eventually.of_forall fun n => by rw [step_one_zero D hd n, step_one_zero D hd D.residue, mul_zero]
  have hU7 := D.cannot_straddle 7 0 0 (by rw [hk]; decide) hcompat
  norm_num [hd, hk] at hU7
  have hU7' := hU7.resolve_left hL7'.not_ge
  have hL3' : 3 * a + 2 * w - 2 * p < 1 - 2 * anchor := by linarith only [hU7', hL3, hpf]
  let l : ℝ := (1 - 3 * (a + p₁)) / 2
  have hR3 : 1 - 2 * l < 3 * a + w + 2 * p := by dsimp [l]; linarith only [hw, hp₁]
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - (2 : ZMod D.step) * 0 = (3 : ZMod D.step) * D.residue :=
    Eventually.of_forall fun n => by rw [step_one_zero D hd n, step_one_zero D hd D.residue, mul_zero, sub_zero, mul_zero]
  have havoid := D.avoids_repeated_reflection (h := 3) (j := 2) (l := l) (u := anchor) hP
    (by rw [hk]; decide) (by norm_num [anchor]) hres (by norm_num [hk, hd]; exact hL3')
    (by norm_num [hk, hd]; exact hR3)
  have ht : 0 ≤ t := by dsimp [t, quarterCutoff]; linarith only [hal]
  have hprefix : P anchor ≤ P (max t l) := by
    apply prefix_le_of_no_above hP (by norm_num [anchor]) (ht.trans (le_max_left _ _))
    filter_upwards [havoid] with n hn
    intro z _ hzF hzU
    by_contra! hzV
    exact hn z hzF (step_one_zero D hd z)
      ((mul_le_mul_of_nonneg_right (le_max_right t l) (Nat.cast_nonneg n)).trans hzV.le) hzU
  by_cases hl : l ≤ t
  · rw [max_eq_left hl] at hprefix
    norm_num [benchmark]
    linarith only [hprefix, hZ, hpUpper, hal]
  · rw [max_eq_right (le_of_not_ge hl)] at hprefix
    have hwidth : P l - P t ≤ l - t := profile_sub_le hP.toIsProfile (le_of_not_ge hl)
    have hl' : l - t = 1 / 4 - 7 * a / 4 - (3 * p₀ + 9 * p) / 8 := by
      dsimp [l, t, quarterCutoff, p₁]
      ring
    rw [hl'] at hwidth
    change 1 / 4 - 3 * a / 2 - p₀ / 2 ≤ benchmark at hcap
    linarith only [hwidth, hZ, hprefix, hcap, hpf]

private theorem parity_window_cap {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U F P a) (hclass : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0)
    (ha : a ≤ 1 / 6)
    (he : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (z : ZMod 2) = 0 →
      (z : ℝ) ≤ anchor * n → (1 / 5 : ℝ) * n ≤ z)
    (ho : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (z : ZMod 2) = 1 →
      (z : ℝ) ≤ anchor * n → (z : ℝ) ≤ (1 / 3 - a) * n) :
    P anchor ≤ 1 / 40 + (1 / 6 - a) / 2 := by
  classical
  have hs : 0 ≤ anchor := by norm_num [anchor]
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs (by decide : 0 < 2)
    (by simp : IsUnit ((1 : ℕ) : ZMod 2))
  let X (r : ℕ) (n : ℕ) := labelMembers (F n) ⌊anchor * n⌋₊ 2 (r : ZMod 2)
  have hmass (r : ℕ) : Tendsto (fun n => ((X r n).card : ℝ) / n) U (𝓝 (D.mass r / 2)) := by
    have h := (D.mass_limit r).div_const 2
    have hone : (((1 : ℕ) : ZMod 2)⁻¹) = 1 := by rw [Nat.cast_one, ZMod.inv_one]
    simp only [hone, one_mul] at h
    refine h.congr fun n => ?_
    dsimp [X]
    ring
  have hsub : insert 0 E ⊆ ({0, 1} : Finset ℕ) := by
    intro r hh
    rcases Finset.mem_insert.mp hh with rfl | hr
    · simp
    · obtain ⟨hl, hh⟩ := Finset.mem_Ioo.mp (hE hr)
      have : r = 1 := by omega
      simp [this]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => D.mass_nonneg r)
  rw [← D.total] at hsum
  norm_num [Finset.sum_insert] at hsum
  have hmem (r n z : ℕ) (hz : z ∈ X r n) :
      0 < z ∧ z ∈ F n ∧ (z : ZMod 2) = r ∧ (z : ℝ) ≤ anchor * n := by
    obtain ⟨⟨hz₀, hz₁⟩, hzF, hzr⟩ := mem_labelMembers.mp hz
    exact ⟨hz₀, hzF, hzr, (Nat.cast_le.mpr hz₁).trans (Nat.floor_le (by positivity))⟩
  have heven : D.mass 0 / 2 ≤ (1 / 20 : ℝ) / 2 := by
    have hθ : Tendsto (fun n : ℕ => (0 : ℝ) / n) U (𝓝 0) := by simp
    apply labelWidth_le_radius (hd := by decide) (hh := (by decide : 2 ≤ 4)) (0 : ZMod 2)
      (by norm_num) hP.le_atTop hP.omits (hclass.mono fun _ hn => by rw [hn, mul_zero]) _ hθ (hmass 0)
    filter_upwards [he] with n hn
    intro z hz
    obtain ⟨hz₀, hzF, hzr, hzS⟩ := hmem 0 n z hz
    refine ⟨hzF, hzr, ?_, ?_⟩
    · norm_num
      exact hn z hz₀ hzF hzr hzS
    · norm_num
      exact hzS.trans (mul_le_mul_of_nonneg_right (by norm_num [anchor]) (Nat.cast_nonneg n))
  let θ (n : ℕ) : ℝ := max 0 (a * n - (leastPositive (F n) : ℝ))
  have hθ : Tendsto (fun n => θ n / n) U (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := a)).sub hP.scale)
    rw [sub_self, max_self] at h
    refine h.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [θ]
    rw [← max_div_div_right hn'.le, zero_div, sub_div, mul_div_cancel_right₀ _ hn'.ne']
  have hodd : D.mass 1 / 2 ≤ (1 / 6 - a) / 2 := by
    apply labelWidth_le_radius (hd := by decide) (hh := (by decide : 2 ≤ 6)) (1 : ZMod 2)
      (sub_nonneg.mpr ha) hP.le_atTop hP.omits (hclass.mono fun _ hn => by rw [hn]; decide) _ hθ (hmass 1)
    filter_upwards [ho] with n hn
    intro z hz
    obtain ⟨hz₀, hzF, hzr, hzS⟩ := hmem 1 n z hz
    have hzmin : leastPositive (F n) ≤ z := Nat.sInf_le (show 0 < z ∧ z ∈ F n from ⟨hz₀, hzF⟩)
    have hzmin' : (leastPositive (F n) : ℝ) ≤ z := by exact_mod_cast hzmin
    have hθn : a * n - (leastPositive (F n) : ℝ) ≤ θ n := le_max_right _ _
    have huv := hn z hz₀ hzF (by simpa only [Nat.cast_one] using hzr) hzS
    refine ⟨hzF, hzr, ?_, ?_⟩
    · linarith only [hzmin', hθn]
    · linarith only [huv, le_max_left (0 : ℝ) (a * n - (leastPositive (F n) : ℝ))]
  linarith only [hsum, heven, hodd]

private theorem quarter_odd_cap {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U F P a) (hclass : ∀ᶠ n in U, 420 ∣ n)
    (hal : 71 / 560 ≤ a) (har : a ≤ 9 / 65)
    (D : DonorGeometry U F a (quarterCutoff a - a) (P (quarterCutoff a - a)))
    (hd : D.step = 2) (hk : D.parameter = 1) (hres : D.residue ≠ 0)
    (hpf : quarterDonorFloor a < P (quarterCutoff a - a))
    (hneed : benchmark < 1 / 7 - 3 * a / 4 + quarterShell a) : P anchor ≤ benchmark := by
  let w := D.span
  let t := quarterCutoff a
  let p := P (t - a)
  let p₀ := quarterDonorFloor a
  change p₀ < p at hpf
  have hw : 2 * p ≤ w := by simpa [hk, hd, w, p, t] using D.packing.1
  have hwHi : w ≤ t - 2 * a := by
    have h := D.packing.2.2
    change w ≤ t - a - a at h
    linarith only [h]
  have hspan : 2 * p₀ ≤ t - 2 * a := by linarith only [hw, hwHi, hpf]
  obtain ⟨-, -, hL₆, hU₆, hL₅, hcross, hU₄⟩ := quarter_two_checks hal har hneed hspan
  have htop := hwHi
  dsimp [t, quarterCutoff] at htop
  have hL₆' : 6 * a + 2 * w - 4 * p < 1 - 1 / 5 := by linarith only [htop, hL₆, hpf]
  have hU₆' : 1 - a < 6 * a + 4 * w + 4 * p := by linarith only [hw, hU₆, hpf]
  have hL₅' : 5 * a + 2 * w - 4 * p < 1 - anchor := by linarith only [htop, hL₅, hpf]
  have hcross' : 1 < 6 * a + 4 * w + 12 * p := by linarith only [hcross, hw, hpf]
  have hU₄' : 1 - 2 * (1 / 3 - a) < 4 * a + 2 * w + 4 * p := by linarith only [hU₄, hw, hpf]
  let v : ℝ := ((1 - (5 * a + 3 * w + 4 * p)) + (1 - (4 * a + 2 * w - 4 * p)) / 2) / 2
  have hSplit₁ : 1 - v < 5 * a + 3 * w + 4 * p := by dsimp [v]; linarith only [hcross']
  have hSplit₂ : 4 * a + 2 * w - 4 * p < 1 - 2 * v := by dsimp [v]; linarith only [hcross']
  have : NeZero D.step := ⟨by rw [hd]; decide⟩
  have hresidue : D.residue = 1 := by
    have hval : D.residue.val < 2 := D.residue.val_lt.trans_le hd.le
    have hval₀ : D.residue.val ≠ 0 := by
      intro hh
      have hv := ZMod.natCast_zmod_val D.residue
      rw [hh, Nat.cast_zero] at hv
      exact hres hv.symm
    have hval₁ : D.residue.val = 1 := by omega
    simpa only [hval₁, Nat.cast_one] using (ZMod.natCast_zmod_val D.residue).symm
  have hpar {z r : ℕ} (h : (z : ZMod 2) = (r : ZMod 2)) : (z : ZMod D.step) = r := by
    rw [ZMod.natCast_eq_natCast_iff' z r D.step, hd]
    exact (ZMod.natCast_eq_natCast_iff' z r 2).mp h
  have hclass₂ := hclass.mono fun n hn =>
    (ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn)
  have hcompat (h j r : ℕ) (hm : D.step ∣ h + j * r) :
      ∀ᶠ n : ℕ in U, (n : ZMod D.step) - (j : ZMod D.step) * r = (h : ZMod D.step) * D.residue := by
    filter_upwards [hclass₂] with n hn
    rw [hresidue, mul_one, sub_eq_iff_eq_add, ← Nat.cast_mul, ← Nat.cast_add,
      hpar (show (n : ZMod 2) = (0 : ℕ) from hn), Nat.cast_zero,
      (ZMod.natCast_eq_zero_iff _ D.step).mpr hm]
  have hl₅ : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - 1 = (5 : ZMod D.step) * D.residue := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using (hcompat 5 1 1 (by rw [hd]; decide))
  have hl₄ : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - (2 : ZMod D.step) * 1 = (4 : ZMod D.step) * D.residue := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using (hcompat 4 2 1 (by rw [hd]; decide))
  have hl₆ : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - 0 = (6 : ZMod D.step) * D.residue := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.cast_zero] using
      (hcompat 6 1 0 (by rw [hd]; decide))
  have hOdd₁ := D.avoids_reflection (l := v) (u := anchor) hP
    (by rw [hk]; decide) (by norm_num [anchor]) hl₅ (by norm_num [hk, hd]; exact hL₅')
    (by norm_num [hk, hd]; exact hSplit₁)
  have hOdd₂ := D.avoids_repeated_reflection (h := 4) (j := 2) (l := 1 / 3 - a) (u := min v anchor) hP
    (by rw [hk]; decide) (by norm_num; linarith only [min_le_right v anchor, show anchor ≤ 1 / 2 by norm_num [anchor]])
    hl₄ (by norm_num [hk, hd]; linarith only [hSplit₂, min_le_left v anchor])
    (by norm_num [hk, hd]; exact hU₄')
  let ε := (6 * a + 4 * w + 4 * p - (1 - a)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hU₆']
  have hU₆'' : 1 - (a - ε) < 6 * a + 4 * w + 4 * p := by dsimp [ε]; linarith only [hU₆']
  have hEven := D.avoids_reflection (l := a - ε) (u := 1 / 5) hP
    (by rw [hk]; decide) (by norm_num) hl₆ (by norm_num [hk, hd]; linarith only [hL₆'])
    (by norm_num [hk, hd]; exact hU₆'')
  have ha₆ : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (a - ε) * n ≤ z := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds (sub_lt_self a hε)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    intro z hz hzF
    have hp' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hz' : leastPositive (F n) ≤ z := Nat.sInf_le ⟨hz, hzF⟩
    exact ((lt_div_iff₀ hp').mp hn).le.trans (by exact_mod_cast hz')
  have he : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (z : ZMod 2) = 0 →
      (z : ℝ) ≤ anchor * n → (1 / 5 : ℝ) * n ≤ z := by
    filter_upwards [hEven, ha₆] with n hn haₙ
    intro z hz hzF hzmod _
    exact le_of_not_ge fun hz' => hn z hzF (by simpa only [Nat.cast_zero] using hpar hzmod) (haₙ z hz hzF) hz'
  have ho : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (z : ZMod 2) = 1 →
      (z : ℝ) ≤ anchor * n → (z : ℝ) ≤ (1 / 3 - a) * n := by
    filter_upwards [hOdd₁, hOdd₂] with n hn₁ hn₂
    intro z _ hzF hzmod hzS
    have hzmod' : (z : ZMod D.step) = 1 := by simpa only [Nat.cast_one] using hpar hzmod
    apply le_of_not_ge
    intro hz'
    by_cases hzv : v * n ≤ (z : ℝ)
    · exact hn₁ z hzF hzmod' hzv hzS
    · apply hn₂ z hzF hzmod' hz'
      rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
      exact le_min (le_of_not_ge hzv) hzS
  have hcap := parity_window_cap hP hclass₂ (by linarith only [har]) he ho
  norm_num [benchmark]
  linarith only [hcap, hal]

/-- The doubled window and translated receivers close the second middle exterior strip. -/
theorem exteriorQuarterBound (hdouble : DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark (71 / 560) (9 / 65) := by
  apply scaledPrefixBound_of_profiles
  intro U F P a hP hclass _ hal har hex
  obtain ⟨D, hdk, hpf, hneed⟩ := quarter_donor_of_excess hdouble hP hclass hal har hex
  obtain ⟨hZ, -, hpUpper⟩ := quarter_window_bounds hdouble hP hclass hal har hex
  let t := quarterCutoff a
  let p := P (t - a)
  let p₀ := quarterDonorFloor a
  let w := D.span
  let d := D.step
  let k := D.parameter
  change d * k ≤ 2 at hdk
  change p₀ < p at hpf
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hd₂ := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₂ := (Nat.le_mul_of_pos_left k hd).trans hdk
  have htypes : (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) ∨ (d = 2 ∧ k = 1) := by
    have hds : d = 1 ∨ d = 2 := by omega
    have hks : k = 1 ∨ k = 2 := by omega
    rcases hds with hd' | hd' <;> rcases hks with hk' | hk'
    · exact Or.inl ⟨hd', hk'⟩
    · exact Or.inr (Or.inl ⟨hd', hk'⟩)
    · exact Or.inr (Or.inr ⟨hd', hk'⟩)
    · rw [hd', hk'] at hdk
      omega
  rcases htypes with ⟨hd', hk'⟩ | hcase
  · exact hex.not_ge (quarter_unit_cap hP hal har hZ hpUpper D hd' hk' hpf hneed)
  have hw : 2 * p ≤ w := by
    have h := D.packing.1
    rcases hcase with ⟨hd', hk'⟩ | ⟨hd', hk'⟩
    · norm_num [show D.step = 1 from hd', show D.parameter = 2 from hk'] at h
      exact h
    · norm_num [show D.step = 2 from hd', show D.parameter = 1 from hk'] at h
      exact h
  have hwHi : w ≤ t - 2 * a := by
    have h := D.packing.2.2
    change w ≤ t - a - a at h
    linarith only [h]
  have hspan : 2 * p₀ ≤ t - 2 * a := by linarith only [hw, hwHi, hpf]
  have htop := hwHi
  dsimp [t, quarterCutoff] at htop
  have hpPos := (quarterDonorFloor_pos hal har).trans hpf
  obtain ⟨hU₁, hU₂, -, -, -, -, -⟩ := quarter_two_checks hal har hneed hspan
  rcases hcase with ⟨hd', hk'⟩ | ⟨hd', hk'⟩
  · have hcompat : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((7 + 0 + 0 : ℕ) : ZMod d) * D.residue :=
      Eventually.of_forall fun n => by rw [step_one_zero D hd' n, step_one_zero D hd' D.residue, mul_zero]
    have h := D.cannot_straddle 7 0 0 (by rw [show D.parameter = 2 from hk']; decide) hcompat
    norm_num [show D.step = 1 from hd', show D.parameter = 2 from hk'] at h
    rcases h with h | h
    · linarith only [h, htop, hpPos]
    · linarith only [h, hU₁, hpf, hw]
  · by_cases hr : D.residue = 0
    · have hcompat : ∀ᶠ n : ℕ in U, (n : ZMod d) = ((7 + 0 + 0 : ℕ) : ZMod d) * D.residue := by
        filter_upwards [hclass] with n hn
        have hd420 : d ∣ 420 := by rw [hd']; decide
        rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1), hr, mul_zero]
      have h := D.cannot_straddle 7 0 0 (by rw [show D.parameter = 1 from hk']; decide) hcompat
      norm_num [show D.step = 2 from hd', show D.parameter = 1 from hk'] at h
      have hL₇ := (quarter_unit_checks hal har hneed).1
      rcases h with h | h
      · linarith only [h, hL₇, hpf, htop, hpPos]
      · linarith only [h, hU₂, hpf, hw]
    · exact hex.not_ge (quarter_odd_cap hP (hclass.mono fun _ hn => hn.1) hal har D hd' hk' hr hpf hneed)

/-- The two closed middle exterior intervals meet at `71/560`. -/
theorem anchor_middle_exterior (hdouble : DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark (3 / 28) (9 / 65) := by
  apply ScaledPrefixBound.of_cover
  intro a hal har
  by_cases h : a ≤ 71 / 560
  · exact ⟨_, _, hal, h, exteriorFourSlotBound⟩
  · exact ⟨_, _, le_of_not_ge h, har, exteriorQuarterBound hdouble⟩

end Erdos361.Row20
