module

public import Erdos361.Exact.EighthPlateauSmallReverse
import Erdos361.Exact.EighthPlateauFifteenFlat
import Erdos361.Exact.EighthPlateauSmallPower
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first occupied interval near one fifteenth

Four reversed windows at any actual period below one twelfth leave
a positive prefix. Thirteen copies of this prefix rule out periods
from three fortieths. Reversing at the top of the remaining prefix
then bounds its mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The last part of the first twelfth carries no mass. -/
private theorem eighth_fifteen_gap (D : EighthPlateauData U S P a s)
    (hl : 69 / 1000 ≤ a) (hu : a < 3 / 40) (hc : LongThirdCap U S P) :
    P (1 / 12) ≤ P (3 / 40) := by
  by_contra! h
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by norm_num) h
  let t := min s (1 / 4 + 7 * Y / 4)
  have ht : t ≤ s := min_le_left _ _
  have ht' : t ≤ 1 / 4 + 7 * Y / 4 := min_le_right _ _
  have hq := eighth_plateau_reverse D (hc hy) hy.pos.le 4 ht (by norm_num; linarith)
  norm_num at hq
  have hs := D.hu
  have hA : a < t - 4 * Y := by
    by_contra! hle
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hle] at hq
    unfold t at hq
    rw [min_def] at hq
    split at hq <;> linarith
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  have hwidth := profile_sub_le D.hP.toIsProfile hA.le
  have hcap : P (t - 4 * Y) ≤ a / 13 := by
    by_contra! hgt
    have hw : a / (13 : ℕ) < windowMass P a (t - 4 * Y) := by
      rw [windowMass, profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - 4 * Y - a)
        (by linarith), sub_zero]
      simpa using hgt
    have hr := eighth_plateau_power D (q := 1 / 4) 13 (by decide) (by linarith)
      (by push_cast; linarith) (by
        intro e r he _ hr
        have : (4 : ℝ) * r ≤ e := by exact_mod_cast (show 4 * r ≤ e by omega)
        linarith) hw (t - 4 * Y) (by linarith) le_rfl
    rw [max_eq_right (sub_nonneg.mpr hA.le)] at hr
    linarith
  unfold t at *
  rw [min_def] at *
  split_ifs at * <;> linarith

/-- The largest period through three fortieths leaves more mass than
the whole first twelfth below the four windows. Its span bounds the
mass in that twelfth, so the mixed windows exclude the extra mass. -/
theorem eighth_plateau_fifteen_high (D : EighthPlateauData U S P a s)
    (hl : 69 / 1000 ≤ a) (hu : a < 3 / 40) (hc : LongThirdCap U S P) : False := by
  have hg := eighth_fifteen_gap D hl hu hc
  obtain ⟨y, Y, hy, hY, hY', hw⟩ : ∃ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y ∧
      a ≤ Y ∧ Y ≤ 3 / 40 ∧ P (1 / 12) ≤ Y - a := by
    rcases le_or_gt (P (3 / 40)) 0 with h | h
    · exact ⟨_, a, leastPositive_actualPeriod D.hP D.ha, le_rfl, hu.le, by linarith⟩
    obtain ⟨y, Y, hY, hY', hP, hlim, _, hmem⟩ := exists_prefixTop D.hP (by norm_num) h
    refine ⟨y, Y, ⟨hmem.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, hlim,
      by linarith⟩, hY, hY', ?_⟩
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
    linarith [profile_sub_le D.hP.toIsProfile hY]
  let t := min s (1 / 4 + 7 * Y / 4)
  have ht : t ≤ s := min_le_left _ _
  have ht' : t ≤ 1 / 4 + 7 * Y / 4 := min_le_right _ _
  have hq := eighth_plateau_reverse D (hc hy) hy.pos.le 4 ht (by norm_num; linarith)
  norm_num at hq
  have hs := D.hu
  have hlow : 3 * Y / 4 - 1 / 20 < P (t - 4 * Y) := by
    unfold t at hq ⊢
    rw [min_def] at hq ⊢
    split_ifs at * <;> linarith
  have hmore : P (1 / 12) < P (t - 4 * Y) := by linarith
  have hlt : 1 / 12 < t - 4 * Y :=
    lt_of_not_ge fun h => hmore.not_ge (profile_monotone D.hP.toIsProfile h)
  have hwidth := profile_sub_le D.hP.toIsProfile hlt.le
  have hp : P (1 / 12) < 13 / 120 - 3 * a / 2 := by linarith
  have hhi : a < 13 / 180 := by linarith [profile_nonneg D.hP.toIsProfile (1 / 12)]
  apply hmore.not_ge
  exact (profile_monotone D.hP.toIsProfile (show t - 4 * Y ≤ 1 / 4 - 9 * a / 4 by linarith)).trans
    (eighth_fifteen_flat D hl hhi hc hp.le)

end Erdos361.Reciprocal
