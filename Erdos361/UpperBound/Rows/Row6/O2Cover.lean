module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
public import Erdos361.UpperBound.Rows.Row6.O2LeftPhase
import Erdos361.UpperBound.Rows.Row6.O2EarlyUpperCertificate
import Erdos361.UpperBound.Rows.Row6.O2Empty
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3
import Erdos361.UpperBound.Rows.Row6.O2K4Middle
import Erdos361.UpperBound.Rows.Row6.O2LeftFive
import Erdos361.UpperBound.Rows.Row6.O2LeftFour
import Erdos361.UpperBound.Rows.Row6.O2LeftTypes
import Erdos361.UpperBound.Rows.Row6.O2LeftUnsaturated
import Erdos361.UpperBound.Rows.Row6.O2MiddleFour
import Erdos361.UpperBound.Rows.Row6.O2MiddleTypes
import Erdos361.UpperBound.Rows.Row6.O2StepTwo
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Rows.Row6.O2Unit
import Erdos361.UpperBound.Rows.Row6.O2UpperCertificate
import Erdos361.UpperBound.Rows.Row6.PairCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The remaining donor cases on O2

The actual prefix top gives the period and purity cutoff for the KR5 bound. The interval
certificates handle the small steps on the middle band. On the upper band, the small-donor
bounds exclude the remaining large steps. -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem o2_donor_top_gt (D : O2Donor U S P a) (hp : 0 < P (37 / 84 - 3 * a)) : a < D.b := by
  have hd : (0 : ℝ) < D.d := by exact_mod_cast D.d_pos
  have hk : (0 : ℝ) < D.k := by exact_mod_cast D.k_pos
  exact sub_pos.mp ((mul_pos (mul_pos hd hk) hp).trans_le D.span)

/-- The left O2 type reduction for the actual positive donor of step below eight. -/
theorem o2_left_lev_types_of_donor (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (D : O2Donor U S P a) (hd : D.d < 8) (hexcess : 3 / 28 < P (37 / 84)) :
    D.d = 1 ∧ 1 + 4 * a - 3 * (37 / 84) < D.b - a ∧
      ((D.k = 4 ∧ 1 ≤ D.toPrefixDonor.left 9) ∨ (D.k = 5 ∧ 1 ≤ D.toPrefixDonor.left 10)) :=
  o2_left_lev_types hP hclass ha₁ ha₂ D.toPrefixDonor D.span_hi (D.smallStep hP hd) hexcess

/-- The shortened cutoff and both phase covers bound the whole left O2 band. -/
theorem profile_le_o2_left (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21) :
    P (37 / 84) ≤ 3 / 28 := by
  by_cases hmass : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8
  · exact profile_le_o2_left_of_small_donor hP hclass ha₁ ha₂ hmass
  have hmass' := lt_of_not_ge hmass
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith
  obtain ⟨D⟩ := exists_o2Donor hP (by linarith) hp
  have hd : D.d < 8 := by
    by_contra! hd
    have hdk : 8 ≤ D.d * D.k := hd.trans (Nat.le_mul_of_pos_right D.d D.k_pos)
    have hdk' : (8 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast hdk
    have hspan := (mul_le_mul_of_nonneg_right hdk' hp.le).trans D.span
    linarith [D.b_le]
  exact le_of_not_gt fun hexcess => by
    obtain ⟨hstep, hwidth, htype⟩ := o2_left_lev_types_of_donor hP hclass ha₁ ha₂ D hd hexcess
    have hcases := o2_left_cases_of_excess hP hclass ha₁ ha₂ D hstep hwidth
      (htype.imp (fun h => h.1) (fun h => h.1)) hexcess
    rcases hcases with hU | hS
    · exact hexcess.not_ge (profile_le_o2_left_unsaturated hP hclass ha₁ ha₂ D hstep hU)
    have ha : 0 < a := by linarith
    have hKR := o2_kr5_donor_bound hP hclass (by linarith) (by linarith) (o2_donor_top_gt D hp)
      D.b_le (D.actualPeriod ha) D.mass_eq.symm (D.smallStep hP hd)
      (leastWindowPairCap hP hclass hexcess (by linarith))
    rw [max_eq_left (by linarith only [hwidth, ha₁])] at hKR
    have hspan : D.b - a < 19 / 28 - 13 * a / 2 := by linarith only [hKR, hexcess]
    rcases htype with ⟨hk₄, _⟩ | ⟨hk₅, h₁₀⟩
    · exact hexcess.not_ge (profile_le_o2_left_four hP hclass ha₁ D hstep hk₄ hS hmass'.le hwidth hspan.le)
    exact hexcess.not_ge (profile_le_o2_left_five hP hclass ha₁ D hstep hk₅ hS hmass'.le hwidth hspan.le h₁₀)

/-- The ninth donor block stays below the target and the tenth lies above it in type `(1, 2)`.
The thirteen KR5 rows then exclude strict excess. -/
private theorem profile_le_o2_of_one_two (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 2)
    (hp : 0 < P (37 / 84 - 3 * a)) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ ha₂ hexcess
  have hspan₁ := D.span
  have hspan₂ := D.span_hi
  rw [hd, hk] at hspan₁ hspan₂
  norm_num at hspan₁ hspan₂
  have hclass' : ∀ᶠ n : ℕ in U, D.d ∣ n := Filter.Eventually.of_forall fun n => by rw [hd]; exact one_dvd n
  have h₉ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 9)
    (by rw [hk]; norm_num) (by rw [hd]; norm_num) hclass'
  have h₁₀ := D.toPrefixDonor.no_straddle_of_dvd hP (h := 10)
    (by rw [hk]; norm_num) (by rw [hd]; norm_num) hclass'
  have hL : D.toPrefixDonor.left 9 < 1 := by
    norm_num [A10.PrefixDonor.left, hd, hk]
    linarith [D.b_le]
  have hR : 1 < D.toPrefixDonor.right 10 := by
    norm_num [A10.PrefixDonor.right, hd, hk]
    linarith
  have hright := le_of_not_gt fun h => h₉ ⟨hL, h⟩
  have hleft := le_of_not_gt fun h => h₁₀ ⟨h, hR⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hright hleft
  exact hexcess.not_ge (profile_le_o2_of_two_blocks hP hclass ha₁ ha₂ (o2_donor_top_gt D hp) D.b_le
    (D.actualPeriod (by linarith)) D.mass_eq.symm (D.smallStep hP (by rw [hd]; norm_num))
    (leastWindowPairCap hP hclass hexcess (by linarith)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith))

/-- The middle interval bounds apply to every remaining donor after the consecutive floor. -/
theorem profile_le_o2_middle (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith : a ≤ 16 / 147)
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith [hfloor hexcess]
  have hab := o2_donor_top_gt D hp
  have ha : 0 < a := by linarith
  have hcap := leastWindowPairCap hP hclass hexcess (by linarith)
  have hdk₈ : D.d * D.k < 8 := by
    by_contra! hdk
    have hdk' : (8 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast hdk
    have hspan := (mul_le_mul_of_nonneg_right hdk' hp.le).trans D.span
    linarith [hfloor hexcess, D.b_le]
  have hd := (Nat.le_mul_of_pos_right D.d D.k_pos).trans_lt hdk₈
  have htop := D.actualPeriod ha
  have hstep := D.smallStep hP hd
  have hdk : D.d * D.k ≤ 4 := by
    by_contra! h
    have h₅ : (5 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 5 ≤ D.d * D.k by omega)
    have hp' : 0 < P D.b := D.mass_eq ▸ hp
    have hspan : (D.d : ℝ) * D.k * P D.b ≤ D.b - a := by
      simpa only [← D.mass_eq] using D.span
    exact hexcess.not_ge (profile_le_o2_of_heavy_small_step hP hclass ha₁ (by linarith)
      hfloor hab D.b_le htop D.mass_eq.symm hstep hcap
      (Or.inr ⟨ha₂, (mul_le_mul_of_nonneg_right h₅ hp'.le).trans hspan⟩))
  have hbound := o2_heavy_donor_bound hP hclass ha₁ (by linarith) hab D.b_le htop D.mass_eq.symm hstep hcap
  have hdCases : D.d = 1 ∨ D.d = 2 ∨ D.d = 3 ∨ D.d = 4 := by
    have := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hdk
    have := D.d_pos
    omega
  have hk := D.k_pos
  rcases hdCases with h | h | h | h
  · by_cases hk₁ : D.k = 1
    · exact hexcess.not_ge (profile_le_o2_of_one_one hP hclass (by linarith)
        (by linarith) D h hk₁ hp)
    by_cases hk₂ : D.k = 2
    · exact hexcess.not_ge (profile_le_o2_of_one_two hP hclass ha₁ (by linarith) D h hk₂ hp)
    rw [h, one_mul] at hdk
    rcases (show D.k = 3 ∨ D.k = 4 by omega) with hk₃ | hk₄
    · rcases le_or_gt a (3071 / 32000) with ha' | ha'
      · exact hexcess.not_ge (profile_le_o2_of_one_three_low hP hclass ha₁ ha' D h hk₃)
      rcases le_or_gt a (25 / 252) with ha'' | ha''
      · exact hexcess.not_ge (profile_le_o2_of_one_three_mid hP hclass ha'.le ha'' D h hk₃)
      exact hexcess.not_ge (profile_le_o2_of_one_three_high hP hclass ha''.le ha₂ D h hk₃ hbound)
    · have hblocks := o2_one_four_blocks_of_excess hP hclass ha₁ ha₂ D h hk₄ hbound hexcess
      rcases le_or_gt a (8 / 81) with ha' | ha'
      · exact hexcess.not_ge (profile_le_o2_middle_four hP hclass ha₁ ha' D h hk₄ hblocks.1 hblocks.2 hbound)
      rcases le_or_gt a (16 / 161) with ha'' | ha''
      · exact hexcess.not_ge (profile_le_o2_of_one_four_kr4 hP hclass ha'.le ha'' D h hk₄ hblocks.2 hbound)
      exact hexcess.not_ge (profile_le_o2_of_one_four_high hP hclass ha''.le ha₂ D h hk₄ hbound)
  · rw [h] at hdk
    rcases (show D.k = 1 ∨ D.k = 2 by omega) with hk' | hk'
    · obtain ⟨hlo, h₈, h₁₀⟩ := o2_two_one_blocks_of_excess hP hclass ha₁ ha₂ D h hk' hexcess
      exact hexcess.not_ge (profile_le_o2_of_two_one hP hclass hlo.le ha₂ D h hk' h₈ h₁₀)
    exact hexcess.not_ge (profile_le_o2_of_product_four hP hclass ha₁ ha₂
      D.toPrefixDonor (Or.inr ⟨h, hk'⟩) hbound)
  · rw [h] at hdk
    exact hexcess.not_ge (profile_le_o2_of_three_one hP hclass ha₁ ha₂ D.toPrefixDonor h (by omega))
  · rw [h] at hdk
    exact hexcess.not_ge (profile_le_o2_of_product_four hP hclass ha₁ ha₂
      D.toPrefixDonor (Or.inl ⟨h, by omega⟩) hbound)

/-- On the upper O2 band, the sole small-step type that can have excess is `(1, 1)`. -/
theorem o2_upper_small_step_type_of_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 5 / 48 ≤ a) (ha₂ : a ≤ 16 / 147)
    (D : O2Donor U S P a) (hp : 0 < P (37 / 84 - 3 * a)) (hd : D.d < 8)
    (hexcess : 3 / 28 < P (37 / 84)) : D.d = 1 ∧ D.k = 1 := by
  have hprod : D.d * D.k < 2 := by
    by_contra! h
    have hfloor := o2_profile_le_donor_add_scale hP hclass (by linarith) ha₂
    have hcap := leastWindowPairCap hP hclass hexcess (by linarith)
    have h₂ : (2 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast h
    have hp' : 0 < P D.b := D.mass_eq ▸ hp
    have hspan : (D.d : ℝ) * D.k * P D.b ≤ D.b - a := by
      simpa only [← D.mass_eq] using D.span
    exact hexcess.not_ge (profile_le_o2_of_heavy_small_step hP hclass (by linarith) ha₂
      (fun _ => hfloor) (o2_donor_top_gt D hp) D.b_le (D.actualPeriod (by linarith))
      D.mass_eq.symm (D.smallStep hP hd) hcap
      (Or.inl ⟨ha₁, (mul_le_mul_of_nonneg_right h₂ hp'.le).trans hspan⟩))
  have hd₁ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans_lt hprod
  have hk₁ := (Nat.le_mul_of_pos_left D.k D.d_pos).trans_lt hprod
  have hd₀ := D.d_pos
  have hk₀ := D.k_pos
  omega

/-- Interval bounds, localized duals and the terminal rows exclude a small donor on the upper band. -/
theorem profile_le_o2_of_small_donor_upper (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 5 / 48 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  rcases lt_or_ge a (3179 / 30000) with h | h
  · exact profile_le_o2_of_small_donor_early_upper hP hclass ha₁ h.le hp
  rcases le_or_gt a (2099 / 19572) with ha | ha
  · exact le_of_not_gt fun hexcess =>
      hexcess.not_ge (o2_upper_local_certificate (o2_upper_rows hP hclass (by linarith) hexcess hp) h ha)
  exact profile_le_o2_of_small_donor_tail hP hclass ha.le ha₂ hp

/-- The full upper O2 band, including both endpoints. -/
theorem profile_le_o2_upper (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 5 / 48 ≤ a) (ha₂ : a ≤ 16 / 147) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  rcases lt_or_eq_of_le (profile_nonneg hP.toIsProfile (37 / 84 - 3 * a)) with hp | hp
  swap
  · exact hexcess.not_ge (profile_le_o2_of_empty_donor hP hclass (by linarith) ha₂ hp.symm)
  obtain ⟨D⟩ := exists_o2Donor hP (by linarith) hp
  rcases le_or_gt 8 D.d with hd | hd
  · have hdk : 8 ≤ D.d * D.k := hd.trans (Nat.le_mul_of_pos_right D.d D.k_pos)
    have hdk' : (8 : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast hdk
    have hspan := (mul_le_mul_of_nonneg_right hdk' hp.le).trans D.span
    exact hexcess.not_ge (profile_le_o2_of_small_donor_upper hP hclass ha₁ ha₂ (by linarith [D.b_le]))
  obtain ⟨hd', hk⟩ := o2_upper_small_step_type_of_excess hP hclass ha₁ ha₂ D hp hd hexcess
  exact hexcess.not_ge (profile_le_o2_of_one_one hP hclass (by linarith) ha₂ D hd' hk hp)

/-- The middle and upper bounds cover O2 from `2/21` onward. -/
theorem profile_le_o2_right (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147) :
    P (37 / 84) ≤ 3 / 28 := by
  rcases lt_or_ge a (5 / 48) with ha | ha
  swap
  · exact profile_le_o2_upper hP hclass ha ha₂
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ ha₂ hexcess
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith
  obtain ⟨D⟩ := exists_o2Donor hP (by linarith) hp
  exact hexcess.not_ge (profile_le_o2_middle hP hclass ha₁ ha.le D)

end Erdos361.Row6
