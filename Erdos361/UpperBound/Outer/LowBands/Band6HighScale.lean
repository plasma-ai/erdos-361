module

public import Erdos361.Certificates.LowBandsResidual.Band6Slots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The band-six single-row scales above the recorded cover -/

@[expose] public section

namespace Erdos361

open Certificates.BandsScalar (real profileOK_sound)
open Certificates.LowBandsResidual

/-- From `1/10` to `3/28` there is one row, and its terminal rank bounds close at the baseline
in either top alternative. -/
theorem band6_high_rows_le (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ} (ha : 1 / 10 ≤ a)
    (ha' : a ≤ 3 / 28) (hmodel : ScalarRowModel 6 a residualSmall6 residualLarge6
      (real (band6TopCap fixed)) (real (band6StripCap fixed)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i ≤ bandBaseline 6 := by
  have hjoin : bandJoin 6 = 9 / 56 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 6 = 1 / 56 := by norm_num [bandBaseline]
  have ha₀ : 0 < a := by linarith
  have hjoin₀ : 0 < bandJoin 6 := by rw [hjoin]; norm_num
  have hfloor : ⌊bandJoin 6 / a⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg hjoin₀.le ha₀.le), Nat.cast_one,
      le_div_iff₀ ha₀, div_lt_iff₀ ha₀, hjoin]
    constructor <;> linarith
  let w := bandJoin 6 - a
  let h := scalarArity a (bandJoin 6)
  have hlast : mass 0 ≤ scalarLast residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) a w h := by
    have hM : 0 < ⌊bandJoin 6 / a⌋₊ := by rw [hfloor]; decide
    simpa [hfloor, w, h] using hmodel.2 hM
  have hrec : (6 : ℝ) ≤ 1 / bandJoin 6 := by rw [hjoin]; norm_num
  have hh : 6 ≤ h := (Nat.le_floor hrec).trans (floor_recip_le_scalarArity ha₀ hjoin₀)
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨hP, hL, -⟩ := profileOK_sound profile6_ok
  have hp6 : residualSmall6 6 = 2 / 9 := by
    change real (⟨2, 8⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have hl6 : residualLarge6 6 = 2 / 11 := by
    change real (⟨2, 10⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have hp : residualSmall6 h ≤ 2 / 9 := (hP hh).trans_eq hp6
  have hl : residualLarge6 h ≤ 2 / 11 := (hL hh).trans_eq hl6
  have hw : 0 ≤ w := by dsimp [w]; rw [hjoin]; linarith
  have hw' : w ≤ 17 / 280 := by dsimp [w]; rw [hjoin]; linarith
  have hsmall : a * residualSmall6 h / 2 ≤ 1 / 56 := by
    linarith [mul_le_mul_of_nonneg_left hp ha₀.le]
  have hlarge : w * residualLarge6 h ≤ 1 / 56 := by
    linarith [mul_le_mul_of_nonneg_left hl hw]
  have htail : a / (h : ℝ) ≤ 1 / 56 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < h)]
    linarith
  rw [hfloor, Finset.sum_range_one, hbase]
  refine hlast.trans ?_
  unfold scalarLast
  exact (min_le_left _ _).trans ((min_le_right _ _).trans
    (max_le ((min_le_left _ _).trans hsmall) (max_le hlarge htail)))

end Erdos361
