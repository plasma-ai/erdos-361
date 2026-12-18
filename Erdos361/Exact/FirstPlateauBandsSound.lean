module

import all Erdos361.UpperBound.Rows.Row1.SaturatedBandSound
public import Erdos361.Exact.FirstPlateauChecks
public import Erdos361.Exact.FirstPlateauBands

public import Erdos361.UpperBound.Rows.Row1.SaturatedBands
public import Erdos361.Certificates.Row1Middle.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Interpreting strict saturated scores -/

@[expose] public section

namespace Erdos361.Row1.FirstPlateau

open Certificates Certificates.MovingCells Certificates.Row1Middle

/-- The kernel checks imply all real width and budget inequalities for the strip endpoints. -/
theorem strict_bands {lo ell : NQ} {b : SatBands} (h : satBandsOK lo ell b = true)
    (hs : strictBands lo b = true) :
    (ell.val : ℝ) ≤ 1 ∧ Nonempty (StrictTailBands lo.val ell.val) := by
  simp only [satBandsOK, Bool.and_eq_true, Bool.or_eq_true, and_assoc] at h
  obtain ⟨hlo, hell, hell', hf, hf13, hfh, hf13h, hht, hts, hfb, hf13b, hhb, htb, htop, _, _⟩ := h
  obtain ⟨h13, hlarge⟩ := Bool.and_eq_true_iff.mp hs
  have hlo' : (27 / 1000 : ℝ) ≤ lo.val := by
    have h := cast_le hlo
    change ((NQ.ofFrac 27 1000).val : ℝ) ≤ lo.val at h
    rw [cast_ofFrac 27 1000 (by decide)] at h
    norm_num at h
    exact h
  have hell₀ : (9 / 16 : ℝ) ≤ ell.val := by
    have h := cast_le hell
    change ((NQ.ofFrac 9 16).val : ℝ) ≤ ell.val at h
    rw [cast_ofFrac 9 16 (by decide)] at h
    norm_num at h
    exact h
  have hell₁ : (ell.val : ℝ) ≤ 1 := by simpa [NQ.val_ofNat] using cast_le hell'
  have hts' := cast_le hts
  have hconst : (((79 / 280 : NQ).val : ℚ) : ℝ) = 79 / 280 := by
    change ((NQ.ofFrac 79 280).val : ℝ) = _
    norm_num [cast_ofFrac 79 280 (by decide)]
  have hconst' : (((79 / 140 : NQ).val : ℚ) : ℝ) = 2 * (79 / 280 : ℝ) := by
    change ((NQ.ofFrac 79 140).val : ℝ) = _
    norm_num [cast_ofFrac 79 140 (by decide)]
  have hfb' := cast_lt hfb
  have hhb' := cast_lt hhb
  simp only [NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, Rat.cast_add, Rat.cast_mul,
    Rat.cast_natCast, Nat.cast_ofNat] at hfb' hhb'
  norm_num at hfb' hhb'
  have hf13b' : 2 * (b.firstThirteen.val : ℝ) < 2 * ell.val - 1 ∨
      7 * (b.firstThirteen.val : ℝ) < ell.val := by
    rcases hf13b with h | h
    · left
      have h' := cast_lt h
      simp only [NQ.val_add, NQ.val_nsmul, NQ.val_ofNat, Rat.cast_add, Rat.cast_mul,
        Rat.cast_natCast, Nat.cast_ofNat] at h'
      norm_num at h'
      linarith only [h']
    · right
      simpa [NQ.val_nsmul, Rat.cast_mul, Rat.cast_ofNat] using cast_lt h
  have htb' : 3 * (b.third.val : ℝ) < ell.val ∨ (b.third.val : ℝ) = b.half.val := by
    rcases htb with h | h
    · exact Or.inl (by simpa [NQ.val_nsmul, Rat.cast_mul, Rat.cast_ofNat] using cast_lt h)
    · exact Or.inr (le_antisymm (cast_le h) (cast_le hht))
  have h13' := cast_lt h13
  have hlarge' := cast_lt hlarge
  have he0 : (((13 / 20 : NQ).val : ℚ) : ℝ) = 13 * (1 / 20 : ℝ) := by
    change ((NQ.ofFrac 13 20).val : ℝ) = _
    norm_num [cast_ofFrac 13 20 (by decide)]
  have he1 : (((1 / 20 : NQ).val : ℚ) : ℝ) = 1 / 20 := by
    change ((NQ.ofFrac 1 20).val : ℝ) = _
    norm_num [cast_ofFrac 1 20 (by decide)]
  have he2 : (((3 / 13 : NQ).val : ℚ) : ℝ) = 3 / 13 := by
    change ((NQ.ofFrac 3 13).val : ℝ) = _
    norm_num [cast_ofFrac 3 13 (by decide)]
  simp only [satScoreThirteen, NQ.val_add, NQ.val_nsmul, Rat.cast_add, Rat.cast_mul,
    Nat.cast_ofNat, cast_tsub (cast_lt hf13).le, cast_tsub (cast_le hf13h),
    cast_tsub (cast_le hht), cast_tsub hts', hconst, he0] at h13'
  simp only [satScoreLarge, NQ.val_add, NQ.val_nsmul, NQ.val_divNat, NQ.val_mul,
    Rat.cast_add, Rat.cast_mul, Rat.cast_div, Nat.cast_ofNat,
    cast_tsub (cast_lt hf).le, cast_tsub (cast_le hfh), cast_tsub (cast_le hht),
    cast_tsub hts', hconst, he1, he2] at hlarge'
  norm_num at h13' hlarge'
  exact ⟨hell₁, ⟨⟨b.first.val, b.firstThirteen.val, b.half.val, b.third.val, hlo', hell₀,
    cast_lt hf, cast_lt hf13, cast_le hfh, cast_le hf13h, cast_le hht, hconst ▸ hts',
    by linarith, hf13b', by linarith, htb', hconst' ▸ cast_lt htop,
    by linarith only [h13'], by linarith only [hlarge']⟩⟩⟩

end Erdos361.Row1.FirstPlateau
