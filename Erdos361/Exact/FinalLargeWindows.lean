module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.SevenEndDonorProjection
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.TypedRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first two windows at the last switch

At a minimum below nine fifty-sixths the entry estimate forces a full
terminal interval. It excludes both a saturated pair and a surplus in
a triple of windows. The direct two-window bound then covers the range
up to seventeen hundredths.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- With a full interval below one half, a repeated window satisfying the
four-slot budget carries at most one quarter of a period. -/
theorem final_large_quarter (hP : StandingProfile U S P a)
    (heven : ∀ᶠ n : ℕ in U, Even n) (ha : 0 < a) {l c u : ℝ} (hl : 0 ≤ l)
    (hlc : l < c) (hc : c < 1 / 2) (hfull : P c - P l = c - l)
    (hu : 0 ≤ u) (hbudget : 4 * u ≤ 1 + a) : windowMass P a u ≤ a / 4 := by
  by_contra! h
  have hδ : 0 < windowMass P a u + windowMass P a u - a / 2 := by linarith
  obtain ⟨d, _, A, B, _, _, _, _, hd, _, _, _, hzero, hsub, _, _, _, _, _, hθ, hsat⟩ :=
    saturatedWindowPair_profile hP heven (leastPositive_actualPeriod hP ha) hu le_rfl
      (by linarith) (by linarith) hδ
  have hAB : (0 : ZMod d) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hzero (hsub hzero)
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z, ζ, hz, hlim, _, hζ⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop hl)
    (tendsto_floor_mul_div hP.le_atTop (hl.trans hlc.le)) hlc (fun n => (n : ZMod d))
    (by linarith [div_pos (sub_pos.mpr hlc) (show (0 : ℝ) < d by exact_mod_cast hd)])
  have hsmall := hθ.eventually (gt_mem_nhds ha)
  have hlow := hlim.eventually (gt_mem_nhds (hζ.trans_lt hc))
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn, hno, ht, ⟨_, _, hfill⟩, ⟨hzS, hzm⟩, hzn⟩ :=
    (hpos.and
      (hP.omits.and (hsmall.and (hsat.and (hz.and hlow))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz' := (div_lt_iff₀ hn').mp hzn
  have hzn' : z n ≤ n := by exact_mod_cast (show (z n : ℝ) ≤ n by linarith)
  have hrest : n - z n ∈ S n := by
    apply hfill
    · rwa [Nat.cast_sub hzn', hzm, sub_self]
    · rw [Nat.cast_sub hzn']
      linarith [(div_lt_iff₀ hn').mp ht, mul_le_mul_of_nonneg_right hbudget hn'.le]
  exact hno (by simpa only [Nat.add_sub_of_le hzn'] using (S n).add_mem hzS hrest)

/-- The first two windows force strict inequality at the second switch
when the minimum lies between one seventh and seventeen hundredths. -/
theorem final_large_windows (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha₁ : 1 / 7 ≤ a) (ha₂ : a ≤ 17 / 100) :
    P (37 / 84) < 3 / 28 := by
  have ha : 0 < a := by linarith
  rcases le_or_gt (9 / 56) a with h | h
  · have hwin := (A5.twoWindows hP h420 ha (σ := 37 / 84) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rw [max_eq_right (by linarith)] at hwin
    linarith
  by_contra! hm
  set t := (1 + 2 * a) / 3 with ht
  have ht₀ : 0 ≤ t := by linarith
  have ht₁ : t < 37 / 84 := by linarith
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hentry := A5.entry hP h420 (by linarith) (by linarith)
  rw [hz ((1 - 4 * a) / 3) (by linarith), sub_zero, ← ht] at hentry
  have hsite := profile_sub_le hP.toIsProfile ht₁.le
  have htail : P (37 / 84) - P t = 37 / 84 - t := by linarith
  have heven := h420.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have hshort := final_large_quarter hP heven ha ht₀ ht₁ (by norm_num) htail
    (u := t - a) (by linarith) (by linarith)
  -- Move the first slot into the full interval and pay for the shift in the last slot.
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.mpr ht₁)
    (show 0 < a / 12 by linarith))
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hδ'
  have hfill : P (t + δ) - P t = (t + δ) - t := by
    linarith [profile_sub_le hP.toIsProfile (show t ≤ t + δ by linarith),
      profile_sub_le hP.toIsProfile (show t + δ ≤ 37 / 84 by linarith)]
  have htriple := seven_end_projection hP ha ht₀ (by linarith) hfill
    (by decide : 2 ≤ 3) ![t + δ, t, t - a - δ] 0 rfl
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; linarith)
  simp [Fin.sum_univ_three, windowMass] at htriple
  rw [hz (t - a - δ - a) (by linarith)] at htriple
  rw [windowMass, hz (t - a - a) (by linarith)] at hshort
  linarith [profile_sub_le hP.toIsProfile (show t - a ≤ t + δ - a by linarith),
    profile_sub_le hP.toIsProfile (show t - a - δ ≤ t - a by linarith)]

end Erdos361.Reciprocal
