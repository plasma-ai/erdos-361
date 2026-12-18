module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Main
import Erdos361.UpperBound.Anchors.A3.Bound
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Combining the scale ranges of middle row 22

Row 22 is `P(s) ≤ R(s) = (4s - 3/5)/11` on multiples of `420` for `s ∈ [91/240, 27/70]`. On
multiples of `11` it follows from row 4, since `R(91/240) = 1/12` and
`R(27/70) = 1/12 + 27/70 - 23/60`. Off `11`, the least scales split into the tiny range
`[0, 1/285]`, the window range `[1/285, 1/24]`, anchor A2 on `[1/24, 1/10]`, the large range
`[1/10, 29/215]` and anchor A3 from `29/215`. A2 and A3 are proved; row 4 and the other three
ranges enter as hypotheses. -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

/-- **A scale range of row 22 off `11`.** On multiples of `420` that `11` does not divide, a
least scale in `[lo, hi]` gives `P(s) ≤ (4s - 3/5)/11` at every cutoff `s ∈ [91/240, 27/70]`. -/
def Range (lo hi : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    lo ≤ a → a ≤ hi → P s ≤ (4 * s - 3 / 5) / 11

/-- Adjacent scale ranges combine at their shared endpoint. -/
theorem Range.join {lo mid hi : ℝ} (h₁ : Range lo mid) (h₂ : Range mid hi) : Range lo hi := by
  intro U S P a s hP hclass hs₁ hs₂ hlo hhi
  rcases le_or_gt a mid with h | h
  · exact h₁ U S P a s hP hclass hs₁ hs₂ hlo h
  · exact h₂ U S P a s hP hclass hs₁ hs₂ h.le hhi

/-- `P(23/60) ≤ 1/12` gives the ramp: below `23/60` by inclusion, above it by the site bound. -/
theorem ramp_of_anchor {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) (h₀ : P (23 / 60) ≤ 1 / 12) {s : ℝ} (hs₁ : 91 / 240 ≤ s)
    (hs₂ : s ≤ 27 / 70) : P s ≤ (4 * s - 3 / 5) / 11 :=
  (T7.profile_le_of_le hP h₀ s).trans (max_le (by linarith) (by linarith))

/-- **Middle row 22** from row 4 and the tiny, window and large ranges off `11`. -/
theorem holds_of_ranges (hrow4 : (⟨4620, 23 / 60, 23 / 60, 0, 1 / 12⟩ : MiddleRow).Holds)
    (htiny : Range 0 (1 / 285)) (hwindows : Range (1 / 285) (1 / 24))
    (hlarge : Range (1 / 10) (29 / 215)) :
    (⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩ : MiddleRow).Holds := by
  have h4620 : MiddleThreshold 4620 (23 / 60) (1 / 12) := by
    simpa using (middleRow_point_iff _ _ _).mp hrow4
  intro s hs₁ hs₂
  norm_num at hs₁ hs₂ ⊢
  rw [show (4 / 11 : ℝ) * s + -(3 / 55) = (4 * s - 3 / 5) / 11 by ring]
  refine middleThresholdOfProfiles 420 s _ (by linarith) (by linarith) (by linarith) ?_
  intro U S P a hP hS ha0 has hlt
  have hS' : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) := hS.mono fun _ h => ⟨h.1, h.2.1⟩
  rcases U.em (fun n => 11 ∣ n) with h11 | h11
  · -- multiples of `4620`: row 4
    have hS4620 : ∀ᶠ n in U, 4620 ∣ n ∧ n ∉ S n := by
      filter_upwards [hS, h11, hP.omits] with n hn h11n hnot
      exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 420 11) hn.1 h11n,
        hnot⟩
    have h₀ := profileLeOfThreshold (U : Filter ℕ) S P 4620 (23 / 60) (1 / 12) hP.toIsProfile
      (by norm_num) hS4620 h4620
    linarith [ramp_of_anchor hP.toIsProfile h₀ hs₁ hs₂]
  · have hS11 : ∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n := (hS.and h11).mono fun _ h => ⟨h.1.1, h.2⟩
    have hle : P s ≤ (4 * s - 3 / 5) / 11 := by
      rcases le_or_gt a (1 / 285) with h₁ | h₁
      · exact htiny U S P a s hP hS11 hs₁ hs₂ ha0 h₁
      rcases le_or_gt a (1 / 24) with h₂ | h₂
      · exact hwindows U S P a s hP hS11 hs₁ hs₂ h₁.le h₂
      rcases le_or_gt a (1 / 10) with h₃ | h₃
      · exact ramp_of_anchor hP.toIsProfile (A2.scaledPrefixBound.profile_le hP hS' h₂.le h₃)
          hs₁ hs₂
      rcases le_or_gt a (29 / 215) with h₄ | h₄
      · exact hlarge U S P a s hP hS11 hs₁ hs₂ h₃.le h₄
      · exact ((A3.scaledPrefixBound s s).profile_le hP hS' h₄.le has).trans
          (max_le (by linarith) (by linarith))
    linarith

end Erdos361.Row22
