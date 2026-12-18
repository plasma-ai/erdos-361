module

public import Erdos361.UpperBound.General.Windows
import Erdos361.Exact.EarlyPlateauAnchor
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large minima on the plateau above one quarter

The anchor and the missing initial segment force a last window of
density above one quarter. Projecting its fourfold sum limits the
whole prefix to two sevenths of its remaining width.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- The least scale of an extremal profile lies outside the open interval `(11/120, 1/5)`. -/
theorem early_plateau_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 4 < s) (hu : s ≤ 31 / 120) (hm : P s = 1 / 20)
    (ha : 11 / 120 < a) (hb : a < 1 / 5) : False := by
  have ha₀ : 0 < a := by linarith only [ha]
  have has : a ≤ s := by linarith only [hl, hb]
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hw : 1 / 4 * a < windowMass P a s := by
    unfold windowMass
    rcases le_total a (3 / 25) with h | h
    · have hp := early_plateau_anchor hP hd (sub_nonneg.mpr has) (by linarith only [ha, hu])
      linarith only [hp, hu, hm, h]
    rcases le_total a (s - a) with h' | h'
    · linarith only [profile_sub_le hP.toIsProfile h', hzero, hu, hm, h]
    · linarith only [profile_monotone hP.toIsProfile h', hzero, hm, hb]
  obtain ⟨e, T, b, w, C, he, hn, -, -, hodd, heven, -, -, -, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := 4) (β := 1 / 4) hP (leastPositive_actualPeriod hP ha₀)
      (hd.mono fun _ h => h.1) (by decide) (by decide) (by norm_num)
      (ha₀.le.trans has) (by norm_num; linarith only [ha, hu]) hw
  have he₇ : 7 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hn (by decide)
  have hrank : 7 * (C.card : ℝ) ≤ 2 * e := by
    suffices 7 * C.card ≤ 2 * e by exact_mod_cast this
    have h₄ : Even (4 : ℕ) := ⟨2, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have := heven h₄ h
      omega
    · have := hodd h₄ h
      omega
  have hlabels : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ C := by
    filter_upwards [hev] with n h z hz hzT
    rw [← h.2.2.2.2.1, ← ZMod.cast_natCast h.2.2.2.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hp := Row19.mul_profile_sub_le_of_labels hP.toIsProfile he hT hlabels ha₀.le has
  rw [min_self, max_eq_right (sub_nonneg.mpr has), sub_self, max_self, mul_zero, add_zero,
    hzero, sub_zero] at hp
  have hwidth : 7 * P s ≤ 2 * (s - a) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr he : (0 : ℝ) < e)
    linarith only [hp, mul_le_mul_of_nonneg_right hrank (sub_nonneg.mpr has)]
  linarith only [hwidth, hm, ha, hu]

end Erdos361.Reciprocal
