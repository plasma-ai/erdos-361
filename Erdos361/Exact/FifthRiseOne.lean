module

public import Erdos361.Exact.FifthRiseLevData
import Erdos361.Exact.FifthRiseProjection
import Erdos361.Exact.FifthRiseRefine
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The step-one, parameter-one prefix with three windows -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- The fivefold reflection forces the minimum above the range allowed
by the reflected doubles of the prefix. -/
theorem fifth_rise_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a r s b : ℝ} (D : FifthRiseData U S P a r s)
    (L : FifthRiseLev U S P a r (r - 2 * a) b 1 1)
    (ha : 1 / 9 < a) (hb : 3 * a ≤ r) (hp : 0 < P (r - 2 * a))
    (hq : windowMass P a (r - a) ≤ a / 4)
    (ht : 2 * windowMass P a r + windowMass P a (r - a) ≤ a) : False := by
  have hl := D.hl
  have hm := D.hm
  have htop := L.hbt
  have hpack := L.hpack
  have h₈ := (L.hexcl 8 (by decide)).1 (by decide)
  norm_num at hpack h₈
  have hsum : windowMass P a r + windowMass P a (r - a) + P (r - 2 * a) = r - 3 / 10 := by
    unfold windowMass
    rw [show r - a - a = r - 2 * a by linarith]
    linarith only [hm]
  have hmin : 8 / 65 ≤ a := by
    rcases h₈ with h | h <;> linarith
  have h₂ : P (2 * a) ≤ windowMass P a (r - a) := by
    have hx := leastPositive_actualPeriod D.hP D.ha
    have hmono := (windowMassBounds U S P _ a D.hP.toIsProfile hx).1
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (2 * a - a)
      (by linarith)
    simpa only [windowMass, hz, sub_zero] using hmono (show 2 * a ≤ r - a by linarith only [hb])
  -- Use the two equal slots filling the budget left by r.
  let v := (1 + a - r) / 2
  have hv : 0 ≤ v := by dsimp [v]; linarith [D.hr]
  have htri := fifth_rise_triple D hv hv (by dsimp [v]; linarith)
  have hcost : P v + (b - a) - P (r - 2 * a) ≤
      3 / 10 - 29 * a / 16 + max 0 (v - a - 2 * a) := by
    have hsite := profile_sub_le_max D.hP.toIsProfile (2 * a) (v - a)
    rw [show windowMass P a v = P v - P (v - a) from rfl] at htri
    linarith only [htri, hsite, h₂, hsum, hq, ht, htop]
  have h₅ := fifth_rise_reflect D L hp (h := 5) (by decide) r (1 - 2 * a - r)
  norm_num at h₅
  rw [max_eq_left (by linarith)] at h₅
  have heq : 2 * v = 1 + a - r := by dsimp [v]; linarith
  have hscale : 1 ≤ r + 5 * a := by
    by_contra! h
    rw [max_eq_right (by linarith)] at hcost
    rw [max_eq_left (by linarith)] at h₅
    have hsite := profile_sub_le D.hP.toIsProfile (show v ≤ 1 - 2 * a - r by linarith)
    linarith only [h₅, hcost, hsite, heq, hm, hl, hmin]
  rw [max_eq_left (by linarith)] at hcost
  rw [max_eq_right (by linarith)] at h₅
  have hlow : 32 / 255 ≤ a := by
    have hmono := profile_monotone D.hP.toIsProfile (show 1 - 2 * a - r ≤ v by linarith)
    linarith only [h₅, hcost, hmono, hm]
  have hblock := fifth_rise_block D L hp (h := 2) (f := 2) (by decide) (by decide) r v
  norm_num at hblock
  rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hblock
  linarith only [hblock, hcost, hm, hlow]

end Erdos361.Reciprocal
