module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.P8Low.Data
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P8LowRanks
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.Anchors.A10.P8Sample
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The low positive meshes of the P8 anchor -/

@[expose] public section

open Filter

namespace Erdos361.A10

open Erdos361.Certificates
open Erdos361.Certificates.P8Low

private theorem sevenPowerCap : PowerRankCap 7 (4 / 21) := by
  intro n e _ C hn he hne hC hmiss hcard _
  have hnot : ¬ e ∣ 60 := fun hd => hne (hd.trans hn)
  exact (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr
    (p8_seven_rank (seven_le_of_not_dvd_sixty he hnot) hn hnot hC hmiss hcard)

private theorem eightPowerCap : PowerRankCap 8 (3 / 14) := by
  intro n e _ C hn he hne _ hmiss _ hpartial
  have hnot : ¬ e ∣ 60 := fun hd => hne (hd.trans hn)
  exact (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr
    (p8_eight_rank (seven_le_of_not_dvd_sixty he hnot) hn hmiss (hpartial 4 (by decide) (by decide)))

private theorem ninePowerCap : PowerRankCap 9 (5 / 21) := by
  intro _ _ _ _ hn he hne _ _ hcard _
  have hnot : ¬ _ ∣ 60 := fun hd => hne (hd.trans hn)
  exact (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr
    (p8_nine_rank (seven_le_of_not_dvd_sixty he hnot) hcard)

private theorem fourthPowerCap {h : ℕ} (hh : h = 12 ∨ h = 13 ∨ h = 14) :
    PowerRankCap h (17 / 84) := by
  intro _ _ _ _ hn he hne _ _ hcard _
  have hnot : ¬ _ ∣ 60 := fun hd => hne (hd.trans hn)
  exact (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr
    (p8_fourth_rank (seven_le_of_not_dvd_sixty he hnot) hh hcard)

private theorem three_close {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a q : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 14 ≤ a) (ha' : a ≤ 27 / 308)
    (hCap : PowerRankCap h q) (hh : 0 < h) (hq : 0 ≤ q)
    (hbudget : (h : ℝ) * (2 / 7 - 2 * a) ≤ 1 + a)
    (hwidth : 0 ≤ 2 / 7 - 3 * a)
    (hdiv : a / 2 + a / (h : ℝ) ≤ 3 / 56)
    (hfixed : a / 2 + q * (2 / 7 - 3 * a) ≤ 3 / 56) :
    P (2 / 7) ≤ 3 / 56 := by
  by_contra! hPbig
  have hp := p8_sample_cap hP hS (by linarith) (by linarith) hPbig
  have hthird := projectedPower_window hP hS (by linarith) (by linarith) hh hbudget hCap
  rw [show 2 / 7 - 2 * a - a = 2 / 7 - 3 * a by ring, max_eq_right hwidth] at hthird
  have h₁ := min_le_left (a / (h : ℝ)) (2 / 7 - 3 * a)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right a (2 / 7 - 3 * a)) hq
  have hthird' := hthird.trans (max_le (show _ ≤ 3 / 56 - a / 2 by linarith only [hdiv, h₁])
    (show _ ≤ 3 / 56 - a / 2 by linarith only [hfixed, h₂]))
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    (2 / 7 - 3 * a) (by linarith)
  unfold windowMass at hp hthird'
  rw [show 2 / 7 - a - a = 2 / 7 - 2 * a by ring] at hp
  rw [show 2 / 7 - 2 * a - a = 2 / 7 - 3 * a by ring, hzero] at hthird'
  linarith

private theorem four_close {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 15 ≤ a) (ha' : a ≤ 1 / 14)
    (hh : h = 12 ∨ h = 13 ∨ h = 14)
    (hthirdBudget : (7 : ℝ) * (2 / 7 - 2 * a) ≤ 1 + a)
    (hfourthBudget : (h : ℝ) * (2 / 7 - 3 * a) ≤ 1 + a)
    (hwidth : 0 ≤ 2 / 7 - 4 * a)
    (hfixed : (1 / 2 + 4 / 21) * a + (17 / 84) * (2 / 7 - 4 * a) ≤ 3 / 56)
    (hdiv : (1 / 2 + 4 / 21) * a + min (a / (h : ℝ)) (2 / 7 - 4 * a) ≤ 3 / 56) :
    P (2 / 7) ≤ 3 / 56 := by
  by_contra! hPbig
  have hp := p8_sample_cap hP hS ha (by linarith) hPbig
  have hthird := projectedPower_window hP hS (by linarith) (by linarith)
    (by decide : 0 < 7) hthirdBudget sevenPowerCap
  have hthird' : windowMass P a (2 / 7 - 2 * a) ≤ 4 / 21 * a := by
    apply hthird.trans
    apply max_le
    · exact (min_le_left _ _).trans (by norm_num; linarith)
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hh₀ : 0 < h := by rcases hh with rfl | rfl | rfl <;> decide
  have hfourth := projectedPower_window hP hS (by linarith) (by linarith) hh₀
    hfourthBudget (fourthPowerCap hh)
  rw [show 2 / 7 - 3 * a - a = 2 / 7 - 4 * a by ring, max_eq_right hwidth] at hfourth
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right a (2 / 7 - 4 * a))
    (by norm_num : (0 : ℝ) ≤ 17 / 84)
  have hfourth' := hfourth.trans (max_le (show _ ≤ 3 / 56 - (1 / 2 + 4 / 21) * a by linarith)
    (show _ ≤ 3 / 56 - (1 / 2 + 4 / 21) * a by linarith only [hfixed, h₁]))
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    (2 / 7 - 4 * a) (by linarith)
  unfold windowMass at hp hthird' hfourth'
  rw [show 2 / 7 - a - a = 2 / 7 - 2 * a by ring] at hp
  rw [show 2 / 7 - 2 * a - a = 2 / 7 - 3 * a by ring] at hthird'
  rw [show 2 / 7 - 3 * a - a = 2 / 7 - 4 * a by ring, hzero] at hfourth'
  linarith

/-- The positive P8 initial meshes through the meeting point with the late donor. -/
theorem p8_low_scaled : ScaledPrefixBound 60 (2 / 7) (3 / 56) (1 / 15) (27 / 308) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hbig
  apply hbig.not_ge
  by_cases h₁ : a ≤ 1 / 14
  · by_cases h₂ : a ≤ 19 / 280
    · have h := RankHigh.checkList_sound fourTwelveData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact ha) (by norm_num [NQ.val, NQ.den]; exact h₂)
      norm_num [fourTwelveData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      exact four_close hP hS ha h₁ (Or.inl (show (12 : ℕ) = 12 from rfl))
        (by linarith only [h0]) (by norm_num; linarith only [h1]) (by linarith only [h2])
        (by linarith only [h3]) (by norm_num; linarith [min_le_left (a / 12) (2 / 7 - 4 * a), h4])
    by_cases h₃ : a ≤ 3 / 43
    · have h := RankHigh.checkList_sound fourThirteenData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact le_of_not_ge h₂) (by norm_num [NQ.val, NQ.den]; exact h₃)
      norm_num [fourThirteenData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      exact four_close hP hS ha h₁ (Or.inr (Or.inl (show (13 : ℕ) = 13 from rfl)))
        (by linarith only [h0]) (by norm_num; linarith only [h1]) (by linarith only [h2])
        (by linarith only [h3]) (by norm_num; linarith [min_le_left (a / 13) (2 / 7 - 4 * a), h4])
    by_cases h₄ : a ≤ 4 / 57
    · have h := RankHigh.checkList_sound fourFourteenEarlyData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact le_of_not_ge h₃) (by norm_num [NQ.val, NQ.den]; exact h₄)
      norm_num [fourFourteenEarlyData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      exact four_close hP hS ha h₁ (Or.inr (Or.inr (show (14 : ℕ) = 14 from rfl)))
        (by linarith only [h0]) (by norm_num; linarith only [h1]) (by linarith only [h2])
        (by linarith only [h3]) (by norm_num; linarith [min_le_left (a / 14) (2 / 7 - 4 * a), h4])
    · have h := RankHigh.checkList_sound fourFourteenLateData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact le_of_not_ge h₄) (by norm_num [NQ.val, NQ.den]; exact h₁)
      norm_num [fourFourteenLateData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      exact four_close hP hS ha h₁ (Or.inr (Or.inr (show (14 : ℕ) = 14 from rfl)))
        (by linarith only [h0]) (by norm_num; linarith only [h1]) (by linarith only [h2])
        (by linarith only [h3]) (by norm_num; linarith [min_le_right (a / 14) (2 / 7 - 4 * a), h4])
  · have ha₁ := le_of_not_ge h₁
    by_cases h₂ : a ≤ 9 / 119
    · have h := RankHigh.checkList_sound threeSevenData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact ha₁) (by norm_num [NQ.val, NQ.den]; exact h₂)
      norm_num [threeSevenData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      exact three_close hP hS ha₁ ha' sevenPowerCap (by decide) (by norm_num)
        (by norm_num; linarith only [h0]) (by linarith only [h1])
        (by norm_num; linarith only [h2]) (by linarith only [h3])
    by_cases h₃ : a ≤ 3 / 35
    · have h := RankHigh.checkList_sound threeEightData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact le_of_not_ge h₂) (by norm_num [NQ.val, NQ.den]; exact h₃)
      norm_num [threeEightData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      exact three_close hP hS ha₁ ha' eightPowerCap (by decide) (by norm_num)
        (by norm_num; linarith only [h0]) (by linarith only [h1])
        (by norm_num; linarith only [h2]) (by linarith only [h3])
    · have h := RankHigh.checkList_sound threeNineData_ok (c := a)
        (by norm_num [NQ.val, NQ.den]; exact le_of_not_ge h₃) (by norm_num [NQ.val, NQ.den]; exact ha')
      norm_num [threeNineData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      exact three_close hP hS ha₁ ha' ninePowerCap (by decide) (by norm_num)
        (by norm_num; linarith only [h0]) (by linarith only [h1])
        (by norm_num; linarith only [h2]) (by linarith only [h3])

end Erdos361.A10
