module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandTerminalBounds
import Erdos361.Exact.TwoBandMidDonor
import Erdos361.Exact.TwoBandMidFixed
import Erdos361.Exact.TwoBandMidFourth
import Erdos361.Exact.TwoBandMidJoint
import Erdos361.Exact.TwoBandMidSeven
import Erdos361.Exact.TwoBandMidThird
import Erdos361.Exact.TwoBandMidTrees
import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.UpperBound.Rows.Row26.G27Terminal
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Middle minima on the two-sevenths plateau

The joint and fixed covers handle the smaller scales. Above them,
both endpoint profiles have enough mass at the later cutoff for
the same five interval comparisons.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a B : ℝ}

/-- The later cutoff already exceeds the benchmark of the wider sixfold gate. -/
private theorem mid_six (D : TwoBandTerminal U S P a B)
    (hl : highStart ≤ a) (hu : a ≤ exteriorStart) {t : ℝ}
    (ht : 0 ≤ t) (hb : 6 * t ≤ 1 + a) : windowMass P a t ≤ 2 / 11 * a := by
  have h := profile_monotone D.hP.toIsProfile (show (921 / 3080 : ℝ) ≤ 43 / 140 by norm_num)
  exact T5b.pureSixGate D.hP D.hS ((by norm_num [highStart] : 1 / 55 ≤ highStart).trans hl)
    (hu.trans (by norm_num [exteriorStart])) (by linarith only [D.later, h]) ht hb

/-- Above the two covers, the three leading windows cost at most three
quarters of the scale. The final interval uses the shifted comparison. -/
private theorem mid_upper (D : TwoBandTerminal U S P a B)
    (hp : WindowPairCapUpTo P a anchor) (hl : highStart ≤ a) (hu : a ≤ exteriorStart) :
    False := by
  have hm : benchmark ≤ P anchor := D.later
  have ha : 0 < a := (by norm_num [highStart] : 0 < highStart).trans_le hl
  have h₃ := G27.three_windows_le D.ha
    (by norm_num [anchor, exteriorStart] at hu ⊢; linarith)
    (by norm_num [anchor, highStart] at hl ⊢; linarith) hp
  rcases le_or_gt a (1 / 20) with ha₁ | ha₁
  · have h₆ := mid_six D hl hu (t := anchor - 3 * a)
      (by norm_num [anchor]; linarith) (by norm_num [anchor, highStart] at hl ⊢; linarith)
    rw [windowMass, show anchor - 3 * a - a = anchor - 4 * a by ring] at h₆
    exact two_band_mid_donor_first D.hP D.hS hl ha₁ (by linarith only [hm, h₃, h₆])
  rcases le_total a (1223 / 23100) with ha₂ | ha₂
  · have h₇ := two_band_mid_seven D.hP D.hS ha₁ ha₂ hm
    rw [windowMass, show anchor - 3 * a - a = anchor - 4 * a by ring] at h₇
    exact two_band_mid_donor_second D.hP D.hS ha₁.le ha₂ (by linarith only [hm, h₃, h₇])
  rcases le_total a (anchor / 5) with ha₃ | ha₃
  · obtain ⟨-, -, -, hv, hg, hpair, -⟩ := two_band_mid_third_pairs hp ha₂ ha₃
    exact two_band_mid_trees D.hP D.hS ha₂ ha₃ hm hv hg hpair
      (two_band_mid_third_growth hp D.hP D.hS ha₂ ha₃ hm)
      (two_band_mid_third_floor hp D.hP D.hS ha₂ ha₃ hm)
  rcases le_total a (1223 / 20020) with ha₄ | ha₄
  · exact two_band_mid_fourth D.hP D.hS hm hp (by norm_num [anchor] at ha₃; linarith) ha₄
  have h₆ := mid_six D hl hu (t := anchor - 2 * a)
    (by norm_num [anchor, exteriorStart] at hu ⊢; linarith) (by norm_num [anchor]; linarith)
  have htrim := G27.strip_score D.hP ha
    (by norm_num [anchor]; linarith) (by norm_num [anchor, exteriorStart] at hu ⊢; linarith) hp h₆
  exact two_band_mid_donor_trim D.hP D.hS ha₄ hu (by linarith only [hm, htrim])

/-- Neither endpoint admits a minimum in the middle range. -/
theorem two_band_mid (D : TwoBandTerminal U S P a B) (hp : WindowPairCapUpTo P a (921 / 3080))
    (hl : 27 / 1000 < a) (hu : a ≤ 151 / 2310) : False := by
  rcases le_total a (1223 / 29260) with h | h
  · rcases D.hB with ⟨rfl, -⟩ | ⟨rfl, h11⟩
    · exact two_band_mid_joint D hp hl h
    · have hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n) := by
        filter_upwards [D.hS, h11] with n hn hn'
        exact ⟨(show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hn.1 hn', hn.2⟩
      exact two_band_mid_fixed D hclass hp hl h
  exact mid_upper D hp h hu

end Erdos361.Reciprocal
