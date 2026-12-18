module

public import Erdos361.Exact.FifthRiseLevData
import Erdos361.Exact.FifthRiseProjection
import Erdos361.Exact.FifthRiseRefine
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The remaining step-one donors in the three-window case

For parameters two and three, the doubles give a lower bound on the
mass through twice the donor maximum. Reflect the fifth power of the
donor against two intervals ending at one minus five times the minimum.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- The two reflected intervals cannot both fit their bounds. -/
private theorem fifth_rise_deficit {a r b p q δ : ℝ}
    (hr : 23 / 60 < r) (hw : 2 * p ≤ b - a) (hb : b ≤ r - 2 * a)
    (h₁ : r - 3 / 10 ≤ q + a / 4 + p) (h₂ : q + r - 3 / 10 - p ≤ a)
    (h₃ : 3 * p + 2 * q ≤ a)
    (hδ : δ = 2 * (b - a) - 3 * p ∨ δ = 3 * (b - a) - 6 * p)
    (hleft : q ≤ max 0 (r + 5 * a - 1) + max 0 (6 * a + 2 * b - 1) +
      max 0 (1 - 7 * b) + δ)
    (hright : q + 3 * p ≤ max 0 (r + 5 * a - 1) + max 0 (6 * a + 2 * b - 1) +
      (a - q) / 2 + max 0 ((1 - 5 * a - r) / 2) + δ) : False := by
  rcases le_total (r + 5 * a) 1 with h | h
  · rw [max_eq_left (by linarith : r + 5 * a - 1 ≤ 0)] at hleft hright
    rw [max_eq_right (by linarith : 0 ≤ (1 - 5 * a - r) / 2)] at hright
    rcases max_choice 0 (6 * a + 2 * b - 1) with hmax | hmax <;>
      rcases max_choice 0 (1 - 7 * b) with hm | hm <;>
      rcases hδ with hd | hd <;> linarith
  · rw [max_eq_right (by linarith : 0 ≤ r + 5 * a - 1),
      max_eq_left (by linarith : (1 - 5 * a - r) / 2 ≤ 0)] at hright
    rcases max_choice 0 (6 * a + 2 * b - 1) with hmax | hmax <;>
      rcases hδ with hd | hd <;> linarith

/-- A step-one donor with parameter two or three is impossible. -/
theorem fifth_rise_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a r s b : ℝ} {j : ℕ} (D : FifthRiseData U S P a r s)
    (L : FifthRiseLev U S P a r (r - 2 * a) b 1 j)
    (ha : 1 / 9 < a) (hp : 0 < P (r - 2 * a))
    (hq : windowMass P a (r - a) ≤ a / 4)
    (ht : 2 * windowMass P a r + windowMass P a (r - a) ≤ a)
    (hj : 2 ≤ j) (hj' : j ≤ 3) : False := by
  let p := P (r - 2 * a)
  let q := windowMass P a r
  let x := (1 + a - r) / 2
  let δ := j * (b - a) - ((j * (j + 1) / 2 : ℕ) : ℝ) * p
  have hl := D.hl
  have hr := D.hr
  have hbt := L.hbt
  have hab := L.hab
  have hx : 2 * x = 1 + a - r := by dsimp [x]; linarith
  have he : q + windowMass P a (r - a) + p = r - 3 / 10 := by
    unfold q p windowMass
    rw [show r - a - a = r - 2 * a by ring]
    linarith [D.hm]
  have h₁ : r - 3 / 10 ≤ q + a / 4 + p := by linarith
  have h₂ : q + r - 3 / 10 - p ≤ a := by linarith
  have hw : 2 * p ≤ b - a := by
    have hpack := L.hpack
    rw [Nat.cast_one, one_mul] at hpack
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (2 : ℝ) ≤ j) hp.le).trans hpack
  have hd : 3 * p ≤ P (2 * b) - P (2 * a) := by
    have h := fifth_rise_double D L hp
    rwa [min_eq_left (by change 3 * p ≤ p + (b - a); linarith)] at h
  have h₃ : 3 * p + 2 * q ≤ a := by
    have h := fifth_rise_triple D (u := r) (v := 2 * b)
      (by linarith) (by linarith) (by linarith)
    rw [show windowMass P a r = q from rfl, windowMass] at h
    linarith only [h, hd, profile_monotone D.hP.toIsProfile
      (show 2 * b - a ≤ 2 * a by linarith)]
  have hδ : δ = 2 * (b - a) - 3 * p ∨ δ = 3 * (b - a) - 6 * p := by
    rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl <;> norm_num [δ]
  have hlip : q ≤ P (1 - 5 * a) - P (1 - 6 * a) + max 0 (r + 5 * a - 1) := by
    have hz := windowMassBounds U S P _ a D.hP.toIsProfile (leastPositive_actualPeriod D.hP D.ha)
    have hu : windowMass P a (1 - 5 * a) = P (1 - 5 * a) - P (1 - 6 * a) := by
      rw [windowMass, show 1 - 5 * a - a = 1 - 6 * a by ring]
    rw [← hu]
    change windowMass P a r ≤ _
    rcases le_total r (1 - 5 * a) with h | h
    · exact (hz.1 h).trans (le_add_of_nonneg_right (le_max_left _ _))
    · linarith only [hz.2.1 _ _ h, le_max_right 0 (r + 5 * a - 1)]
  have hbound : q + P (2 * b) ≤ P (1 - 5 * a) +
      max 0 (r + 5 * a - 1) + max 0 (6 * a + 2 * b - 1) := by
    have h := profile_sub_le_max D.hP.toIsProfile (1 - 6 * a) (2 * b)
    rw [show 2 * b - (1 - 6 * a) = 6 * a + 2 * b - 1 by ring] at h
    linarith only [h, hlip]
  have href (u : ℝ) : P (1 - 5 * a) - P u ≤ max 0 (1 - 5 * b - u) + δ := by
    have h := fifth_rise_reflect D L hp (h := 5) (by omega) (1 - 5 * a) u
    rw [Nat.cast_ofNat, max_eq_left (by linarith : 1 - 5 * a + 5 * a - 1 ≤ 0)] at h
    dsimp [δ, p]
    linarith only [h]
  apply fifth_rise_deficit hl hw hbt h₁ h₂ h₃ hδ
  · have h := href (2 * b)
    rw [show 1 - 5 * b - 2 * b = 1 - 7 * b by ring] at h
    linarith only [hbound, h]
  · have h := href x
    rw [max_eq_left (by linarith : 1 - 5 * b - x ≤ 0)] at h
    have htrip := fifth_rise_triple D (u := x) (v := x)
      (by linarith) (by linarith) (by linarith)
    rw [show windowMass P a r = q from rfl, windowMass] at htrip
    have h' := profile_sub_le_max D.hP.toIsProfile (2 * a) (x - a)
    rw [show x - a - 2 * a = (1 - 5 * a - r) / 2 by linarith] at h'
    linarith only [hbound, h, htrip, h', hd]

end Erdos361.Reciprocal
