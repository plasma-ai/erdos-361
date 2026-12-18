module

public import Erdos361.Exact.ElevenExtendTransfer
import Erdos361.Exact.ElevenExtendFew
import Erdos361.Exact.ElevenExtendLarge
import Erdos361.Exact.ElevenExtendLev
import Erdos361.Exact.ElevenExtendTenth
import Erdos361.Exact.ElevenExtendTiny
import Erdos361.UpperBound.Rows.Row21.Main
import Erdos361.UpperBound.Rows.Row26.Main
import Erdos361.UpperBound.Rows.T5b.High
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Profiles above the transitions at 43/140 and 11/36

A competitive profile fills the interval from the relevant transition
to the cutoff. At high minimum scales the anchor at 67/220 extends this
full interval to the left. This gives the same fixed pair of endpoints
for both divisibility classes.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

private theorem extend_small (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 11 / 36 ≤ t) (ht : t < s) (hu : t < 4 / 13) (hb : P t ≤ t - 1 / 4)
    (hm : s - 1 / 4 ≤ P s) (ha : 0 ≤ a) (ha' : a ≤ 327 / 5000) : False := by
  let r := min s (4 / 13)
  have hr : t < r := lt_min ht hu
  have hr' : r ≤ 4 / 13 := min_le_right _ _
  have h₁ := Shared.profile_sub_le hP.toIsProfile hr.le
  have h₂ := Shared.profile_sub_le hP.toIsProfile (show r ≤ s from min_le_left _ _)
  have htail : P r - P t = r - t := by linarith
  have heq : P r = r - 1 / 4 := by linarith
  rcases le_total (7 * a) r with h | h
  · exact eleven_extend_tiny hP hS hl hr hr' htail heq ha h
  have hy := leastPositive_actualPeriod hP (by linarith)
  have hscale := eleven_scale hP (hS.mono fun _ hn => hn.1) (by linarith) hr
    (by linarith) htail heq hy
  exact eleven_extend_few hscale (hl.trans hr.le) hr' h ha'

private theorem extend_high (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 11 / 36 ≤ s) (hm : s - 1 / 4 ≤ P s) (ha : 327 / 5000 ≤ a) : P (1 / 4) = 0 := by
  have hbound := T5b.high (D := 420) (aHi := a) (s := 67 / 220) (v := 3 / 55)
    dvd_rfl (by norm_num) (by norm_num)
  have hb := hbound.profile_le hP hS ha le_rfl
  have h₁ := Shared.profile_sub_le hP.toIsProfile (by norm_num : (67 : ℝ) / 220 ≤ 11 / 36)
  have h₂ := Shared.profile_sub_le hP.toIsProfile hl
  have htail : P (11 / 36) - P (67 / 220) = 11 / 36 - 67 / 220 := by linarith
  have heq : P (11 / 36) = 1 / 18 := by linarith
  rcases lt_or_ge a (5 / 36) with h | h
  · obtain ⟨rfl, hf⟩ := eleven_extend_lev hP hS heq htail ha h
    exact (eleven_extend_tenth hP heq htail hf).elim
  have h60 := hS.mono fun _ hn => And.intro (dvd_trans (by decide : 60 ∣ 420) hn.1) hn.2
  exact eleven_extend_large hP h60 le_rfl (by norm_num) (by norm_num) (by norm_num) htail
    (by linarith) (by linarith)

theorem eleven_extend_profile (hl : 43 / 140 < s) (_hu : s ≤ 1 / 3) :
    ElevenExtendProfile 420 s := by
  intro U S P a hP hS ha hm
  rcases le_total a (327 / 5000) with h | h
  · have hrow := Row21.holds (43 / 140) (by norm_num) (by norm_num)
    have hb := Shared.profileLeOfThreshold U S P 420 (43 / 140) _
      hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
    norm_num at hb
    exact (extend_small hP hS (by norm_num) hl (by norm_num) (by linarith) hm ha h).elim
  · exact extend_high hP hS (by linarith) hm h

theorem thirteen_extend_profile (hl : 11 / 36 < s) (_hu : s ≤ 1 / 3) :
    ElevenExtendProfile 4620 s := by
  intro U S P a hP hS ha hm
  have h420 := hS.mono fun _ hn => And.intro (dvd_trans (by decide : 420 ∣ 4620) hn.1) hn.2
  rcases le_total a (327 / 5000) with h | h
  · have hrow := Row26.holds (11 / 36) (by norm_num) (by norm_num)
    have hb := Shared.profileLeOfThreshold U S P 4620 (11 / 36) _
      hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
    norm_num at hb
    exact (extend_small hP h420 le_rfl hl (by norm_num) (by linarith) hm ha h).elim
  · exact extend_high hP h420 hl.le hm h

end Erdos361.Reciprocal
