module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eight copies of the residual prefix at 23/60 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- Surplus in the eighth power would confine the prefix to at
most a fifth of the labels. Its width is too short for this. -/
theorem eighth_join_four_eight_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 11) : P (23 / 60 - 3 * a) ≤ a / 8 := by
  by_contra! h
  let t := 23 / 60 - 3 * a
  have ht : t = 23 / 60 - 3 * a := rfl
  have hat : a ≤ t := by unfold t; linarith
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  have hw : 1 / 8 * a < windowMass P a t := by
    rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - a)
      (by unfold t; linarith), ht]
    linarith
  obtain ⟨e, T, b, w, C, he, hd, -, hr, -, -, -, -, -, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := 8) (β := 1 / 8) D.hP hy (D.hS.mono fun _ h => h.1)
      (by decide) (by decide) (by norm_num) (D.ha.trans hat) (by norm_num [t]; linarith) hw
  have he8 : 8 ≤ e := by
    by_contra! he'
    interval_cases e <;> exact hd (by decide)
  have hrank : 5 * (C.card : ℝ) ≤ e := by exact_mod_cast (show 5 * C.card ≤ e by omega)
  have hA : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ C := by
    filter_upwards [hev] with n hn z hz hzT
    rw [← hn.2.2.2.2.1, ← ZMod.cast_natCast hn.2.2.2.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hb := Row19.mul_profile_sub_le_of_labels D.hP.toIsProfile he hT hA D.ha hat
  rw [min_self, max_eq_right (sub_nonneg.mpr hat), sub_self, max_self,
    profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl] at hb
  have hlim : 5 * P t ≤ t - a := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr he : (0 : ℝ) < e)
    linarith only [hb, mul_le_mul_of_nonneg_right hrank (sub_nonneg.mpr hat)]
  rw [ht] at hlim
  linarith

end Erdos361.Reciprocal
