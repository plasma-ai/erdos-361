module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.ElevenProfile
import Erdos361.Exact.ElevenSideLeft
import Erdos361.UpperBound.Rows.Row19.Donors
import Erdos361.UpperBound.Rows.Row20.Main
import all Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first scales at the plateau endpoint 83/280

Averaging windows back to the lower order-eleven ramp forces
equality one period further to the right. A positive minimum
cannot give equality inside the open ramp. At three tenths
the full first band would make the last window too large.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a B : ℝ}

/-- Use a whole number of periods to reach the lower ramp.
The next window is at least as large as their average. -/
private theorem first_l_step (D : TwoBandTerminal U S P a (83 / 280))
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) (hu : Y ≤ 1 / 280) :
    P (83 / 280 + Y) = (3 * (83 / 280 + Y) - 3 / 10) / 11 := by
  let k := ⌊(83 / 280 - 2 / 9) / Y⌋₊
  have hk : (k : ℝ) * Y ≤ 83 / 280 - 2 / 9 :=
    (le_div_iff₀ hy.pos).mp (Nat.floor_le (div_nonneg (by norm_num) hy.pos.le))
  have hk' : 83 / 280 - 2 / 9 < ((k : ℝ) + 1) * Y :=
    (div_lt_iff₀ hy.pos).mp (Nat.lt_floor_add_one _)
  have hk₀ : 0 < (k : ℝ) :=
    pos_of_mul_pos_left (by linarith only [hk', hu] : 0 < (k : ℝ) * Y) hy.pos.le
  have hrow := Row19.holds (83 / 280 - k * Y)
    (by norm_num; linarith only [hk]) (by norm_num; linarith only [hk', hu])
  have hlow := profileLeOfThreshold U S P 420 (83 / 280 - k * Y) _
    D.hP.toIsProfile (by linarith only [hk]) ((D.hS.mono fun _ hn => hn.1).and D.hP.omits) hrow
  norm_num at hlow
  have hmono := (windowMassBounds U S P y Y D.hP.toIsProfile hy).1
  have hw (i : ℕ) (_ : i ∈ Finset.range k) :
      windowMass P Y (83 / 280 - i * Y) ≤ windowMass P Y (83 / 280 + Y) :=
    hmono ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) hy.pos.le)).trans
      (le_add_of_nonneg_right hy.pos.le))
  have hsum := Finset.sum_le_sum hw
  rw [sum_windowMass_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    windowMass, add_sub_cancel_right, D.hm] at hsum
  have hrow' := Row20.holds (83 / 280 + Y)
    (by norm_num; linarith only [hy.pos]) (by norm_num; linarith only [hu])
  have hupper := profileLeOfThreshold U S P 420 (83 / 280 + Y) _
    D.hP.toIsProfile (by linarith only [hy.pos]) ((D.hS.mono fun _ hn => hn.1).and D.hP.omits) hrow'
  norm_num at hupper
  refine le_antisymm (by linarith only [hupper]) ?_
  apply (mul_le_mul_iff_right₀ hk₀).mp
  linarith only [hlow, hsum]

theorem two_band_small_first_l (D : TwoBandTerminal U S P a B)
    (hB : B = 83 / 280) (hu : a ≤ 1 / 280) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S (3 / 10) 11 μ lam ∧ μ 0 = 3 / 10 := by
  subst B
  have hperiod : ∃ y, IsActualPeriod U S y (1 / 280) := by
    rcases D.ha.eq_or_lt with h | h
    · subst a
      exact T7.exists_period_of_zero D.hP (D.hS.mono fun _ hn => hn.2) (by norm_num)
    have hy := leastPositive_actualPeriod D.hP h
    rcases hu.eq_or_lt with he | he
    · rw [← he]
      exact ⟨_, hy⟩
    · exact (eleven_side_left D.hP D.hS (by linarith) (by linarith)
        (first_l_step D hy hu) h).elim
  obtain ⟨y, hy⟩ := hperiod
  have hm := first_l_step D hy le_rfl
  norm_num at hm
  obtain ⟨heq, hf | hf⟩ := eleven_profile D.hP D.hS hm.ge
  · have hmono := (windowMassBounds U S P _ _ D.hP.toIsProfile hy).1
    have hw := hmono (by norm_num : (1 : ℝ) / 10 ≤ 3 / 10)
    rw [windowMass, windowMass, show (3 : ℝ) / 10 - 1 / 280 = 83 / 280 by norm_num] at hw
    have hh := profile_sub_le D.hP.toIsProfile
      (by norm_num : (1 : ℝ) / 11 ≤ 1 / 10 - 1 / 280)
    linarith only [heq, hf, hw, hh, D.hm]
  · obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U (by norm_num : (0 : ℝ) ≤ 3 / 10) 11
    exact ⟨μ, lam, hL, tendsto_nhds_unique (hL.mass 0) hf⟩

end Erdos361.Reciprocal
