module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinLev
import Erdos361.Certificates.T7Windows.Sound
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The adjacent periods and the exceptional minimum at 23/60

The adjacent periods leave a prefix whose Lev bound is strict at
both ends of the range of their means. At the exceptional minimum,
eight reversed windows leave too much mass for fifteen copies.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.T7Windows Certificates.T7Windows.Kernel

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Evaluate the Lev prefix together with the cost of the four windows. -/
private theorem tiny_eval (x t : NQ) (ht : 0 < (t.val : ℝ)) (hok : plevOK t = true)
    (hcost : NQ.lt (NQ.add x (plevQ t)) bound = true) :
    (x.val : ℝ) + T7.levPrefix (7 / 20) (7 / 20) (2 / 15) t.val < 1 / 12 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr ((NQ.lt_iff _ _).mp hcost)
  rw [NQ.val_add, Rat.cast_add, val_plevQ ht hok] at h
  rwa [show (bound.val : ℝ) = 1 / 12 by norm_num [bound, NQ.val, NQ.den]] at h

/-- Convexity propagates the two strict endpoint bounds to the full interval. -/
private theorem tiny_mean {m : ℝ} (hlo : 1981 / 25650 ≤ m) (hhi : m ≤ 1013 / 12825) :
    m + T7.levPrefix (7 / 20) (7 / 20) (2 / 15) (23 / 60 - 4 * m) < 1 / 12 := by
  have h₀ := tiny_eval ⟨1981, 25649⟩ ⟨3817, 51299⟩ (by norm_num [NQ.val, NQ.den])
    (by decide +kernel) (by decide +kernel)
  have h₁ := tiny_eval ⟨1013, 12824⟩ ⟨3457, 51299⟩ (by norm_num [NQ.val, NQ.den])
    (by decide +kernel) (by decide +kernel)
  norm_num [NQ.val, NQ.den] at h₀ h₁
  obtain ⟨θ, hθ, hθ', hm⟩ := exists_mix hlo hhi
  have ht : 23 / 60 - 4 * m = θ * (3817 / 51300) + (1 - θ) * (3457 / 51300) := by
    linarith only [hm]
  have hmix := (T7.convexOn_levPrefix (by norm_num : (0 : ℝ) ≤ 7 / 20)
    (by norm_num : (0 : ℝ) ≤ 7 / 20) (by norm_num : (0 : ℝ) ≤ 2 / 15)).2
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3817 / 51300))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3457 / 51300)) hθ
    (sub_nonneg.mpr hθ') (by ring)
  simp only [smul_eq_mul] at hmix
  rw [← ht] at hmix
  rcases eq_or_lt_of_le hθ with hθ | hθ
  · rw [← hθ] at hm hmix
    linarith only [hm, hmix, h₁]
  · linarith only [hm, hmix, mul_lt_mul_of_pos_left h₀ hθ,
      mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hθ')]

/-- This includes scale zero, when both periods can have the same prescribed limit. -/
theorem eighth_join_tiny_zero (D : EighthJoinData U S P a) (hf : EighthJoinFree U S)
    (ha : a ≤ 1 / 285)
    (hcap : ∀ (y : ℕ → ℕ) (Y u v : ℝ), IsActualPeriod U S y Y → 0 ≤ u → 0 ≤ v →
      2 * (u + v) ≤ 1 + Y → u + v ≤ 21 / 50 + 3 * Y / 2 →
      windowMass P Y u + windowMass P Y v ≤ Y / 2) : False := by
  obtain ⟨m, hm₀, hm₁, hmass⟩ := T7.profile_le_of_adjacentPeriods D.hP
    (D.hS.mono fun _ hn => hn.2) (r := 1981 / 25650) (c := 21 / 50)
    (s := 23 / 60) D.ha ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcap
  have hm₁' : m ≤ 1013 / 12825 := by linarith only [hm₁]
  have hpos : 0 < 23 / 60 - 4 * m := by linarith only [hm₁']
  linarith only [D.hm, hmass, eighth_join_lev D hf hpos, tiny_mean hm₀ hm₁']

/-- An omitted fifteenth power occupies at most one seventh of its labels. -/
private theorem tiny_fifteen : A10.PowerRankCap 15 (1 / 7) := by
  intro n e _ C h60 he hno _ _ hcard _
  have h7 := A10.seven_le_of_not_dvd_sixty he fun h => hno (h.trans h60)
  have h : 7 * C.card ≤ e := by omega
  have hr : (7 : ℝ) * C.card ≤ e := by exact_mod_cast h
  rw [div_le_iff₀ (Nat.cast_pos.mpr he)]
  linarith

/-- The four pairs force at least 1/240 in the prefix through 1/15. -/
theorem eighth_join_tiny_exception (D : EighthJoinData U S P (19 / 480))
    (hcap : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 235 / 480 →
      windowMass P (19 / 480) u + windowMass P (19 / 480) v ≤ 19 / 480 / 2) : False := by
  have h₀ := hcap (23 / 60) (51 / 480) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := hcap (165 / 480) (70 / 480) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hcap (146 / 480) (89 / 480) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := hcap (127 / 480) (108 / 480) (by norm_num) (by norm_num) (by norm_num)
  have h60 := D.hS.mono fun _ hn => And.intro ((by decide : 60 ∣ 4620).trans hn.1) hn.2
  have hw := A10.projectedPower_window D.hP h60 (by norm_num) (t := 1 / 15)
    (by norm_num) (by decide) (by norm_num) tiny_fifteen
  have hz := Shared.profileZeroBelowScale U S P (19 / 480) D.hP.toIsProfile
    D.hP.scale (1 / 15 - 19 / 480) (by norm_num)
  have hm := D.hm
  norm_num [windowMass, max_def, min_def] at h₀ h₁ h₂ h₃ hw hz hm
  linarith

end Erdos361.Reciprocal
