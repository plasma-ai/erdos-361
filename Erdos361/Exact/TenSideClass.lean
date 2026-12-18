module

public import Erdos361.Exact.TenSideData
import Erdos361.Exact.FinalSwitchProfile
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.Assembly
import Erdos361.UpperBound.Rows.Row26.Main
import Erdos361.UpperBound.Rows.T5b.High
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Propagation of the two order-ten ties

Apply the order-thirteen bound at the larger of the cutoff and 133/440.
For multiples of 60060 use the point bound at 67/220. Fullness in the
first band, the terminal interval or the zero label decides which side
of a tie can retain the corresponding profile.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- The two possible equality cases at the point where the bands and
the terminal interval tie, for minima in the anchor range. -/
def TenSideHighChoice : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    327 / 5000 ≤ a → P (67 / 220) = 3 / 55 →
    P (1 / 10) - P (1 / 11) = 1 / 110 ∨ P (1 / 4) = 0

/-- At equality below the anchor range, the zero label is full. -/
def TenSideRampChoice : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    133 / 440 ≤ s → s < 11 / 36 → 0 ≤ a → a < 327 / 5000 → P s = (4 * s - 1 / 2) / 13 →
    ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S s 13 μ lam ∧ μ 0 = s

/-- On multiples of 60060 equality at 67/220 requires a high minimum. -/
def TenSideSwitchChoice : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a < 327 / 5000 → P (67 / 220) = 3 / 55 → False

/-- Reflections of the sevenfold sums of the first band cover the gap
from three tenths to four elevenths. -/
private theorem band_gap (hP : StandingProfile U S P a) (ha : 327 / 5000 ≤ a)
    (hband : P (1 / 10) - P (1 / 11) = 1 / 110) : P (4 / 11) = P (3 / 10) := by
  have hy := leastPositive_actualPeriod hP (show 0 < a by linarith)
  have hr := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 7) 0
    (bot := 1 / 11) (top := 1 / 10) (b := 3 / 10) (t := 4 / 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hr
  linarith [profile_monotone hP.toIsProfile (by norm_num : (3 : ℝ) / 10 ≤ 4 / 11)]

private theorem high_ramp (hHigh : TenSideHighChoice) (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 133 / 440 ≤ t) (hu : t < 11 / 36) (ha : 327 / 5000 ≤ a)
    (hm : P t = (4 * t - 1 / 2) / 13) :
    t = 133 / 440 ∧ P (1 / 10) - P (1 / 11) = 1 / 110 := by
  have hb := (T5b.high (D := 4620) (aHi := a) (s := 67 / 220) (v := 3 / 55)
    (by decide) (by norm_num) (by norm_num)).profile_le hP hS ha le_rfl
  have ht : t ≤ 67 / 220 := by
    by_contra! h
    linarith [profile_sub_le hP.toIsProfile h.le]
  have hle := profile_monotone hP.toIsProfile ht
  have he : t = 133 / 440 := by linarith
  refine ⟨he, ?_⟩
  rcases hHigh hP hS ha (by linarith) with h | h
  · exact h
  · linarith [profile_sub_le hP.toIsProfile (show 1 / 4 ≤ t by linarith)]

theorem ten_side_free_of_cases (hRamp : TenSideRampChoice) (hHigh : TenSideHighChoice)
    (hl : 3 / 10 < s) (hu : s < 11 / 36) : TenSideFree s := by
  intro U S P a hP hS ha hm
  let t := max s (133 / 440)
  have hst : s ≤ t := le_max_left _ _
  have ht : 133 / 440 ≤ t := le_max_right _ _
  have ht' : t < 11 / 36 := max_lt hu (by norm_num)
  have he : max (3 / 55) ((4 * s - 1 / 2) / 13) = (4 * t - 1 / 2) / 13 := by
    dsimp [t]
    rcases le_total s (133 / 440) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      norm_num
    · rw [max_eq_left h, max_eq_right (by linarith)]
  have hr := Row26.holds t (by norm_num; exact ht) (by norm_num; exact ht'.le)
  have hb := profileLeOfThreshold U S P 4620 t _ hP.toIsProfile (by linarith)
    ((hS.mono fun _ hn => hn.1).and hP.omits) hr
  norm_num at hb
  have hle := profile_monotone hP.toIsProfile hst
  have heq : P t = (4 * t - 1 / 2) / 13 := by linarith
  refine ⟨by linarith, ?_⟩
  rcases lt_or_ge a (327 / 5000) with h | h
  · obtain ⟨μ, lam, hL, hfull⟩ := hRamp hP hS ht ht' ha h heq
    have hts : t = s := by
      by_contra! hne
      linarith [final_strict_of_full_label hP hL hfull (by linarith) (hst.lt_of_ne hne.symm)]
    rw [hts] at hL hfull ht
    exact Or.inr ⟨ht, μ, lam, hL, hfull⟩
  · obtain ⟨hts, hb⟩ := high_ramp hHigh hP hS ht ht' h heq
    exact Or.inl ⟨by linarith, hb⟩

theorem ten_side_div_of_cases (hSwitch : TenSideSwitchChoice) (hHigh : TenSideHighChoice)
    (hl : 3 / 10 < s) (hu : s < 11 / 36) : TenSideDiv s := by
  intro U S P a hP hS ha hm
  have hr := row3_holds (67 / 220) (by norm_num) (by norm_num)
  have hb := profileLeOfThreshold U S P 60060 (67 / 220) _ hP.toIsProfile (by norm_num)
    ((hS.mono fun _ hn => hn.1).and hP.omits) hr
  norm_num at hb
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  have he : P (67 / 220) = 3 / 55 ∧ P s = max (3 / 55) (s - 1 / 4) := by
    rcases le_total s (67 / 220) with h | h
    · have := profile_monotone hP.toIsProfile h
      rw [max_eq_left (by linarith)]
      constructor <;> linarith
    · have := profile_sub_le hP.toIsProfile h
      rw [max_eq_right (by linarith)]
      constructor <;> linarith
  refine ⟨he.2, ?_⟩
  have ha' : 327 / 5000 ≤ a := le_of_not_gt fun h => hSwitch hP hS ha h he.1
  have hd := hS.mono fun _ hn => And.intro (dvd_trans (by decide : 4620 ∣ 60060) hn.1) hn.2
  rcases hHigh hP hd ha' he.1 with h | h
  · have hgap := band_gap hP ha' h
    have h₁ := profile_monotone hP.toIsProfile (show s ≤ 4 / 11 by linarith)
    have h₂ := profile_monotone hP.toIsProfile (show (3 : ℝ) / 10 ≤ 67 / 220 by norm_num)
    exact Or.inl ⟨by linarith, h⟩
  · have := profile_sub_le hP.toIsProfile (show 1 / 4 ≤ s by linarith)
    exact Or.inr ⟨by linarith, h⟩

end Erdos361.Reciprocal
