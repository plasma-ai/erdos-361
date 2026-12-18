module

public import Erdos361.UpperBound.Rows.Row20.FourSlotDonor

import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The odd step-two donor in the first middle exterior strip -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open A15 Shared T6

private theorem odd_donor_profile_le {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U F P a) (hclass : ∀ᶠ n in U, 420 ∣ n)
    (hal : 3 / 28 ≤ a) (har : a ≤ 71 / 560) (D : DonorGeometry U F a (anchor - a) (P (anchor - a)))
    (hd : D.step = 2) (hk : D.parameter = 1) (hr : D.residue ≠ 0)
    (hp : (3 * benchmark - a) / 2 < P (anchor - a))
    (hU₆ : 6 * a + 4 * D.span + 4 * P (anchor - a) ≤ 1) : P anchor ≤ benchmark := by
  classical
  let w := D.span
  let p := P (anchor - a)
  change (3 * benchmark - a) / 2 < p at hp
  change 6 * a + 4 * w + 4 * p ≤ 1 at hU₆
  let Lmax : ℝ := 6 * a + 1 / 2 - 9 * benchmark
  have hs₀ : 0 ≤ anchor := by norm_num [anchor]
  have hs₁ : anchor ≤ 1 := by norm_num [anchor]
  have hw : 2 * p ≤ w := by simpa [w, p, hd, hk] using D.packing.1
  have hwHi : w ≤ anchor - 2 * a := by linarith only [D.packing.2.2]
  have hL₅ : 5 * a + 2 * w - 4 * p < 1 - anchor := by
    norm_num [benchmark] at hp
    norm_num [anchor] at hwHi ⊢
    linarith only [hU₆, hwHi, hp, har]
  have hR₅ : 1 - (1 / 3 - a) < 5 * a + 3 * w + 4 * p := by
    norm_num [benchmark] at hp
    linarith only [hw, hp, har]
  have hL₆ : 6 * a + 2 * w - 4 * p < Lmax := by
    dsimp [Lmax, w, p] at *
    linarith only [hU₆, hp]
  have hR₆ : 1 - a < 6 * a + 4 * w + 4 * p := by
    norm_num [benchmark] at hp
    linarith only [hw, hp, hal]
  have : NeZero D.step := ⟨by rw [hd]; decide⟩
  have hresidue : D.residue = 1 := by
    have hval : D.residue.val < 2 := D.residue.val_lt.trans_le hd.le
    have hval₀ : D.residue.val ≠ 0 := by
      intro hh
      have hv := ZMod.natCast_zmod_val D.residue
      rw [hh, Nat.cast_zero] at hv
      exact hr hv.symm
    have hval₁ : D.residue.val = 1 := by omega
    simpa only [hval₁, Nat.cast_one] using (ZMod.natCast_zmod_val D.residue).symm
  have hpar {z r : ℕ} (h : (z : ZMod 2) = (r : ZMod 2)) : (z : ZMod D.step) = r := by
    rw [ZMod.natCast_eq_natCast_iff' z r D.step, hd]
    exact (ZMod.natCast_eq_natCast_iff' z r 2).mp h
  have hclass₂ : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    hclass.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn)
  have h5r : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - 1 = (5 : ZMod D.step) * D.residue := by
    filter_upwards [hclass₂] with n hn
    have h6z : ((6 : ℕ) : ZMod D.step) = 0 := (ZMod.natCast_eq_zero_iff 6 D.step).mpr
      (by rw [hd]; decide)
    rw [hresidue, mul_one, sub_eq_iff_eq_add, hpar (show (n : ZMod 2) = (0 : ℕ) from hn)]
    norm_num only [Nat.cast_ofNat] at h6z
    rw [Nat.cast_zero, show (5 : ZMod D.step) + 1 = 6 by ring, h6z]
  have h6r : ∀ᶠ n : ℕ in U, (n : ZMod D.step) - 0 = (6 : ZMod D.step) * D.residue := by
    filter_upwards [hclass₂] with n hn
    have h6z : ((6 : ℕ) : ZMod D.step) = 0 := (ZMod.natCast_eq_zero_iff 6 D.step).mpr
      (by rw [hd]; decide)
    norm_num only [Nat.cast_ofNat] at h6z
    rw [hpar (show (n : ZMod 2) = (0 : ℕ) from hn), Nat.cast_zero, sub_zero, h6z, zero_mul]
  have hOdd := D.avoids_reflection (l := 1 / 3 - a) (u := anchor) hP
    (by rw [hk]; decide) hs₁ h5r (by norm_num [hk, hd]; exact hL₅)
    (by norm_num [hk, hd]; exact hR₅)
  let ε := (6 * a + 4 * w + 4 * p - (1 - a)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hR₆]
  have hl₆ : 1 - (a - ε) < 6 * a + 4 * w + 4 * p := by dsimp [ε]; linarith only [hR₆]
  have ha₆ : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 0 < z → z ∈ F n → (a - ε) * n ≤ z := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds (sub_lt_self a hε)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    intro z hz hzF
    have hp' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hz' : leastPositive (F n) ≤ z := Nat.sInf_le ⟨hz, hzF⟩
    exact ((lt_div_iff₀ hp').mp hn).le.trans (by exact_mod_cast hz')
  obtain ⟨E, hE, ⟨M⟩⟩ := exists_massData hP hs₀ (by decide : 0 < 2)
    (by simp : IsUnit ((1 : ℕ) : ZMod 2))
  let members (r : ℕ) (n : ℕ) := labelMembers (F n) ⌊anchor * n⌋₊ 2 (r : ZMod 2)
  have hmass (r : ℕ) : Tendsto (fun n => ((members r n).card : ℝ) / n) U (𝓝 (M.mass r / 2)) := by
    have h := (M.mass_limit r).div_const 2
    have hone : (((1 : ℕ) : ZMod 2)⁻¹) = 1 := by rw [Nat.cast_one, ZMod.inv_one]
    simp only [hone, one_mul] at h
    refine h.congr fun n => ?_
    dsimp [members]
    ring
  have htot : P anchor ≤ M.mass 0 / 2 + M.mass 1 / 2 := by
    have hsub : insert 0 E ⊆ ({0, 1} : Finset ℕ) := by
      intro r hh
      rcases Finset.mem_insert.mp hh with rfl | hr'
      · simp
      · obtain ⟨h₁, h₂⟩ := Finset.mem_Ioo.mp (hE hr')
        have : r = 1 := by omega
        simp [this]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => M.mass_nonneg r)
    rw [← M.total] at hsum
    norm_num [Finset.sum_insert] at hsum
    linarith only [hsum]
  have hmem (r n z : ℕ) (hz : z ∈ members r n) :
      0 < z ∧ z ∈ F n ∧ (z : ZMod 2) = r ∧ (z : ℝ) ≤ anchor * n := by
    obtain ⟨⟨hz₀, hz₁⟩, hzF, hzr⟩ := mem_labelMembers.mp hz
    exact ⟨hz₀, hzF, hzr, (Nat.cast_le.mpr hz₁).trans (Nat.floor_le (by positivity))⟩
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
  have hOddWidth : M.mass 1 / 2 ≤ (1 / 6 - a) / 2 := by
    apply labelWidth_le_radius (hd := by decide) (hh := (by decide : 2 ≤ 6)) (1 : ZMod 2)
      (by linarith only [har] : 0 ≤ 1 / 6 - a) hP.le_atTop hP.omits
      (hclass₂.mono fun _ hn => by rw [hn]; decide) _ hθ (hmass 1)
    filter_upwards [hOdd] with n hn
    intro z hz
    obtain ⟨hz₀, hzF, hzr, hzS⟩ := hmem 1 n z hz
    have hy' : leastPositive (F n) ≤ z :=
      Nat.sInf_le (show 0 < z ∧ z ∈ F n from ⟨hz₀, hzF⟩)
    have hy : (leastPositive (F n) : ℝ) ≤ z := by exact_mod_cast hy'
    have hθn : a * n - (leastPositive (F n) : ℝ) ≤ θ n := le_max_right _ _
    have huv : (z : ℝ) ≤ (1 / 3 - a) * n := le_of_not_ge fun hz' =>
      hn z hzF (by simpa only [Nat.cast_one] using hpar hzr) hz' hzS
    refine ⟨hzF, hzr, ?_, ?_⟩
    · linarith only [hy, hθn]
    · linarith only [huv, le_max_left (0 : ℝ) (a * n - (leastPositive (F n) : ℝ))]
  by_cases hsmall : a ≤ 113 / 1000
  · have hL : Lmax < 1 - anchor := by norm_num [Lmax, anchor, benchmark]; linarith only [hsmall]
    have hEven := D.avoids_reflection (l := a - ε) (u := anchor) hP
      (by rw [hk]; decide) hs₁ h6r (by norm_num [hk, hd]; exact hL₆.trans hL)
      (by norm_num [hk, hd]; exact hl₆)
    have hz : M.mass 0 / 2 = 0 := by
      apply tendsto_nhds_unique (hmass 0)
      apply tendsto_const_nhds.congr'
      filter_upwards [hEven, ha₆] with n hn haₙ
      have hnil : members 0 n = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz₀, hzF, hzr, hzS⟩ := hmem 0 n z hz
        exact hn z hzF (by simpa only [Nat.cast_zero] using hpar hzr) (haₙ z hz₀ hzF) hzS
      simp [hnil]
    norm_num [benchmark] at *
    linarith only [htot, hz, hOddWidth, hal]
  · have hL₀ : 0 ≤ Lmax := by norm_num [Lmax, benchmark]; linarith only [hal]
    have hEven := D.avoids_reflection (l := a - ε) (u := 1 - Lmax) hP
      (by rw [hk]; decide) (by linarith only [hL₀]) h6r
      (by norm_num [hk, hd]; change 6 * a + 2 * w - 4 * p < _; linarith only [hL₆])
      (by norm_num [hk, hd]; exact hl₆)
    let ρ := max (anchor - 1 / 4) (Lmax - 3 / 4)
    have hρ : 0 ≤ ρ := (by norm_num [anchor] : (0 : ℝ) ≤ anchor - 1 / 4).trans (le_max_left _ _)
    have hEvenWidth : M.mass 0 / 2 ≤ ρ / 2 := by
      apply labelWidth_le_radius (hd := by decide) (hh := (by decide : 2 ≤ 4)) (0 : ZMod 2)
        hρ hP.le_atTop hP.omits (hclass₂.mono fun _ hn => by rw [hn, mul_zero]) _
        (tendsto_const_nhds (x := (0 : ℝ)) |> fun h => h.congr fun n => (zero_div (n : ℝ)).symm) (hmass 0)
      filter_upwards [hEven, ha₆] with n hn haₙ
      intro z hz
      obtain ⟨hz₀, hzF, hzr, hzS⟩ := hmem 0 n z hz
      have hLo : (1 - Lmax) * n ≤ z := le_of_not_ge fun hz' =>
        hn z hzF (by simpa only [Nat.cast_zero] using hpar hzr) (haₙ z hz₀ hzF) hz'
      have h₁ : 1 / 4 - ρ ≤ 1 - Lmax := by linarith only [le_max_right (anchor - 1 / 4) (Lmax - 3 / 4)]
      have h₂ : anchor ≤ 1 / 4 + ρ := by linarith only [le_max_left (anchor - 1 / 4) (Lmax - 3 / 4)]
      exact ⟨hzF, hzr, by simpa using (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n)).trans hLo,
        by simpa using hzS.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n))⟩
    have hbound : ρ ≤ 2 * benchmark - (1 / 6 - a) := by
      apply max_le
      · norm_num [anchor, benchmark]; linarith only [hsmall]
      · norm_num [Lmax, benchmark]; linarith only [har]
    linarith only [htot, hOddWidth, hEvenWidth, hbound]

/-- The mixed four-slot ranks and reflected odd donor close the first middle
exterior strip at the geometric anchor. -/
theorem exteriorFourSlotBound : ScaledPrefixBound 420 anchor benchmark (3 / 28) (71 / 560) := by
  apply scaledPrefixBound_of_profiles
  intro U F P a hP hclass _ hal har hex
  obtain ⟨D, hd, hk, hr, hU⟩ := fourSlot_odd_donor_of_excess hP hclass hal har hex
  exact hex.not_ge (odd_donor_profile_le hP (hclass.mono fun _ hn => hn.1) hal har D hd hk hr
    (fourSlot_donor_mass hP hclass hal har hex) hU)

end Erdos361.Row20
