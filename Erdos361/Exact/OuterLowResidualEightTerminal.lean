module

public import Erdos361.UpperBound.Outer.LowBands.Band8Residual
import Erdos361.Certificates.BandsScalar.ProfileSound
import Mathlib.Tactic.Linarith

/-! # The exceptional two-row cell of band eight -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsScalar Certificates.LowBandsResidual

/-- A reflected strip replaces the ordinary terminal bound at the top of
the cell. Below it, arity sixteen gives the required strict bound. -/
theorem outer_low_eight_terminal {a cap strip : ℝ} {mass : ℕ → ℝ}
    (ha : 57 / 1000 ≤ a) (ha' : a ≤ 11 / 180) (hc : cap ≤ 1 / 8)
    (hm : ScalarRowModel 8 a residualSmall8 residualLarge8 cap strip mass)
    (hr : 59 / 1000 ≤ a → a ≤ 11 / 180 → mass 1 ≤ 1 / 16 - a) :
    ∑ i ∈ Finset.range ⌊bandJoin 8 / a⌋₊, mass i ≤ bandBaseline 8 - 1 / 10^12 := by
  have ha₀ : 0 < a := by linarith
  have hM : ⌊bandJoin 8 / a⌋₊ = 2 := by
    rw [bandJoin_eight, Nat.floor_eq_iff (by positivity), le_div_iff₀ ha₀, div_lt_iff₀ ha₀]
    norm_num
    constructor <;> linarith
  rw [hM, Finset.sum_range_succ, Finset.sum_range_one, bandBaseline_eight]
  have hzero : mass 0 ≤ a * (1 / 8) :=
    (hm.1 0 (by rw [hM]; decide)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hc) ha₀.le)
  rcases le_or_gt (59 / 1000) a with hl | hl
  · linarith [hr hl ha']
  let h := scalarArity a (11 / 90 - a)
  have harr : 16 ≤ h := by
    have h16 : 16 < ⌈(1 + a) / (11 / 90 - a)⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ (by linarith)]
      norm_num
      linarith
    unfold h scalarArity
    omega
  obtain ⟨hP, hL, -⟩ := profileOK_sound profile8_ok
  have hp : residualSmall8 h ≤ 2 / 19 := by
    refine (hP harr).trans ?_
    rw [profileSmall, show (profile8.atArity 16).1 = ⟨2, 18⟩ from rfl]
    norm_num [real, NQ.val, NQ.den]
  have hq : residualLarge8 h ≤ 3 / 37 := by
    refine (hL harr).trans ?_
    rw [profileLarge, show (profile8.atArity 16).2 = ⟨3, 36⟩ from rfl]
    norm_num [real, NQ.val, NQ.den]
  have hlast := hm.2 (by rw [hM]; decide)
  rw [hM, bandJoin_eight] at hlast
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, one_mul] at hlast
  have hone : mass 1 ≤ 59 / 16000 := by
    refine hlast.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (max_le ?_
      (max_le ?_ ?_))))
    · refine (min_le_left _ _).trans ?_
      linarith [mul_le_mul_of_nonneg_left hp ha₀.le]
    · linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 11 / 90 - 2 * a by linarith)]
    · have h16 : (16 : ℝ) ≤ h := by exact_mod_cast harr
      change a / (h : ℝ) ≤ _
      rw [div_le_iff₀ (by linarith)]
      linarith
  linarith

end Erdos361.Reciprocal
