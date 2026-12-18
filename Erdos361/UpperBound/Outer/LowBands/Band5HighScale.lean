module

public import Erdos361.Certificates.LowBandsResidual.Band5Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The band-five single-row scales above the recorded cover -/

@[expose] public section

namespace Erdos361

open Certificates.BandsScalar (real profileOK_sound)
open Certificates.LowBandsResidual

/-- Above `2/21` through `5/42` there is one row, and its terminal rank bounds close at the baseline
in either top alternative. -/
theorem band5_high_rows_le (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ} (ha : 2 / 21 < a)
    (ha' : a ≤ 5 / 42) (hmodel : ScalarRowModel 5 a residualSmall5 residualLarge5
      (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ bandBaseline 5 := by
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 5 = 1 / 42 := by norm_num [bandBaseline]
  have ha₀ : 0 < a := by linarith
  have hjoin₀ : 0 < bandJoin 5 := by rw [hjoin]; norm_num
  have hfloor : ⌊bandJoin 5 / a⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg hjoin₀.le ha₀.le), Nat.cast_one,
      le_div_iff₀ ha₀, div_lt_iff₀ ha₀, hjoin]
    constructor <;> linarith
  let w := bandJoin 5 - a
  let h := scalarArity a (bandJoin 5)
  have hlast : mass 0 ≤ scalarLast residualSmall5 residualLarge5 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) a w h := by
    have hM : 0 < ⌊bandJoin 5 / a⌋₊ := by rw [hfloor]; decide
    simpa [hfloor, w, h] using hmodel.2 hM
  have hrec : (5 : ℝ) ≤ 1 / bandJoin 5 := by rw [hjoin]; norm_num
  have hh : 5 ≤ h := (Nat.le_floor hrec).trans (floor_recip_le_scalarArity ha₀ hjoin₀)
  have hh' : (5 : ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨hP, hL, -⟩ := profileOK_sound profile5_ok
  have hp5 : residualSmall5 5 = 1 / 4 := by
    change real (⟨1, 3⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have hl5 : residualLarge5 5 = 10 / 47 := by
    change real (⟨10, 46⟩ : Certificates.NQ) = _
    norm_num [real, Certificates.NQ.val, Certificates.NQ.den]
  have hp : residualSmall5 h ≤ 1 / 4 := (hP hh).trans_eq hp5
  have hl : residualLarge5 h ≤ 10 / 47 := (hL hh).trans_eq hl5
  have hw : 0 ≤ w := by dsimp [w]; rw [hjoin]; linarith
  have hw' : w ≤ 2 / 21 := by dsimp [w]; rw [hjoin]; linarith
  have hsmall : a * residualSmall5 h / 2 ≤ 1 / 42 := by
    linarith [mul_le_mul_of_nonneg_left hp ha₀.le]
  have hlarge : w * residualLarge5 h ≤ 1 / 42 := by
    linarith [mul_le_mul_of_nonneg_left hl hw]
  have htail : a / (h : ℝ) ≤ 1 / 42 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < h)]
    linarith
  rw [hfloor, Finset.sum_range_one, hbase]
  refine hlast.trans ?_
  unfold scalarLast
  exact (min_le_left _ _).trans ((min_le_right _ _).trans
    (max_le ((min_le_left _ _).trans hsmall) (max_le hlarge htail)))

end Erdos361
