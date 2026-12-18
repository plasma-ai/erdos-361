module

public import Erdos361.Certificates.LowBandsResidual.Band5TerminalCapsThrough27
public import Erdos361.UpperBound.Outer.LowBands.Band5TerminalCover
public import Erdos361.UpperBound.Outer.LowBands.TerminalMixedRows
import Erdos361.Certificates.BandsCoupled.CellSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Applying the band-five terminal bounds -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real real_top real_baseline profileOK_sound)
open Certificates.BandsCoupled (lt_real real_add real_divNat real_nonneg real_nsmul real_tsub)

private theorem positive_coefficient {k : ℕ} {q : NQ}
    (h : (NQ.ofNat 0).lt ((NQ.ofNat k).div q) = true) : 0 < k ∧ 0 < real q := by
  have hpos : (0 : ℝ) < (k : ℝ) / real q := by
    simpa only [real, NQ.val_ofNat, NQ.val_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_zero,
      Nat.cast_zero] using
      lt_real h
  rcases div_pos_iff.mp hpos with hpos | hneg
  · exact ⟨Nat.cast_pos.mp hpos.1, hpos.2⟩
  · exact ((Nat.cast_nonneg k).not_gt hneg.1).elim

/-- A checked cell's scalar model bounds each row by its computed frozen cap. -/
theorem band5_frozen_row_le_through27 {c : Band5TerminalCell} {fixed : Bool} {a : ℝ} {mass : ℕ → ℝ}
    (hc : c.check = true) (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) {i : ℕ} (hi : i < c.rows) :
    mass i ≤ real (band5FrozenRowCapThrough27 c fixed i) := by
  have hf := band5Terminal_floor hc ha hlo hhi
  have htop : (0 : ℝ) < bandJoin 5 := by norm_num [bandJoin, bandBaseline]
  have htop_lt : bandJoin 5 < 1 := by norm_num [bandJoin, bandBaseline]
  have hrows : (c.rows : ℝ) * a ≤ bandJoin 5 := by
    have h := Nat.floor_le (show 0 ≤ bandJoin 5 / a by positivity)
    rwa [hf, le_div_iff₀ ha] at h
  have hrowsLo : (c.rows : ℝ) * real c.lo ≤ bandJoin 5 :=
    (mul_le_mul_of_nonneg_left hlo.le (by positivity)).trans hrows
  have hl : 0 < real c.lo := by
    simp only [Band5TerminalCell.check, Bool.and_eq_true] at hc
    have hlow := le_real hc.1.2
    rw [real_divNat, real_top] at hlow
    exact (div_pos htop (by positivity)).trans_le hlow
  have hheight : 0 < bandJoin 5 - (i : ℝ) * a := by
    have hi' : (i : ℝ) < c.rows := by exact_mod_cast hi
    linarith only [hrows, mul_lt_mul_of_pos_right hi' ha]
  have hheight_le : bandJoin 5 - (i : ℝ) * a ≤ bandJoin 5 - (i : ℝ) * real c.lo :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _
  have hheight₀ := hheight.trans_le hheight_le
  let p := scalarArity a (bandJoin 5 - i * a)
  let q := scalarArity (real c.lo) (bandJoin 5 - i * real c.lo)
  have hpq : q ≤ p := scalarArity_mono hl.le hlo.le hheight hheight_le
  obtain ⟨hP, hL, _⟩ := profileOK_sound profile5Through27_ok
  have hp : residualSmall5Through27 p ≤ residualSmall5Through27 q := hP hpq
  have hlarge : residualLarge5Through27 p ≤ residualLarge5Through27 q := hL hpq
  obtain ⟨hp₀, hlarge₀, _⟩ := residual5Through27_caps_nonneg p
  have hcap₀ := real_nonneg (band5TopCap fixed)
  have hhi₀ := ha.le.trans hhi
  have hden₀ : 0 ≤ scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed)) p :=
    le_min (hlarge₀.trans (le_max_right _ _)) hcap₀
  have hden :
      scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed)) p ≤
        scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed)) q :=
    min_le_min_right _ (max_le_max (div_le_div_of_nonneg_right hp (by norm_num)) hlarge)
  have hordinary₀ := scalarRowModel_le_density ha (fun h => (residual5Through27_caps_nonneg h).2)
    hm (by rwa [hf])
  change mass i ≤ a * scalarDensity residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed)) p at hordinary₀
  have hordinary := (hordinary₀.trans (mul_le_mul_of_nonneg_right hhi hden₀)).trans
    (mul_le_mul_of_nonneg_left hden hhi₀)
  by_cases hilast : i = c.rows - 1
  · rw [hilast, real_band5FrozenRowCapThrough27_last (by rw [← hilast]; linarith only [hheight₀])]
    rw [← hilast]
    refine le_min hordinary ?_
    have hlast := hm.2 (show 0 < ⌊bandJoin 5 / a⌋₊ by rw [hf]; omega)
    rw [hf, ← hilast] at hlast
    let w := bandJoin 5 - c.rows * a
    have hw : w ≤ real c.width := by
      rw [real_band5_width hrowsLo]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _
    have hw₀ := real_nonneg c.width
    have hq : 0 < q := by
      have hle : 1 ≤ ⌊1 / (bandJoin 5 - (i : ℝ) * real c.lo)⌋₊ := by
        apply Nat.le_floor
        rw [le_div_iff₀ hheight₀]
        norm_num
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hl.le]
      exact hle.trans (floor_recip_le_scalarArity hl hheight₀)
    have htail : a / (p : ℝ) ≤ real c.hi / (q : ℝ) :=
      (div_le_div_of_nonneg_left ha.le (by exact_mod_cast hq) (by exact_mod_cast hpq)).trans
        (div_le_div_of_nonneg_right hhi (by positivity))
    have hsmallA := (mul_le_mul_of_nonneg_right hhi hp₀).trans (mul_le_mul_of_nonneg_left hp hhi₀)
    have hsmallW := (mul_le_mul_of_nonneg_right hw hp₀).trans (mul_le_mul_of_nonneg_left hp hw₀)
    have hlargeW := (mul_le_mul_of_nonneg_right hw hlarge₀).trans
      (mul_le_mul_of_nonneg_left hlarge hw₀)
    refine hlast.trans ?_
    change scalarLast residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) a w p ≤ _
    unfold scalarLast
    exact min_le_min
      (min_le_min hw (max_le_max
        (min_le_min (div_le_div_of_nonneg_right hsmallA (by norm_num)) hsmallW)
        (max_le_max hlargeW htail)))
      (min_le_min (mul_le_mul_of_nonneg_right hw (real_nonneg _))
        (mul_le_mul_of_nonneg_right hhi hcap₀))
  · rw [real_band5FrozenRowCapThrough27_before hilast (by linarith only [hheight₀])]
    exact hordinary

/-- A checked ordinary sum bounds the whole interval. -/
theorem band5_terminal_plain_le_through27 {c : Band5TerminalCell} {fixed : Bool} {a : ℝ} {mass : ℕ → ℝ}
    (hc : c.check = true) (hplain : (band5FrozenRowSumThrough27 c fixed).le (BandsScalar.baseline 5) = true)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ bandBaseline 5 := by
  rw [band5Terminal_floor hc ha hlo hhi, ← real_baseline]
  exact (band5FrozenRowSumThrough27_sound (fun _ hi => band5_frozen_row_le_through27 hc ha hlo hhi hm hi)).trans
    (le_real hplain)

/-- The physical mixed-row model supplies the three terminal budgets for a checked word. -/
theorem band5_terminal_word_le_through27_of_caps {c : Band5TerminalCell} {fixed : Bool} {w : Band5TerminalWord}
    {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} {cap otherCap : NQ} (hc : c.check = true)
    (hwc : w.checkWithOtherThrough27 c fixed cap otherCap = true)
    (hcap : mass (c.rows - 1) ≤ real cap)
    (hother : (∑ j ∈ (Finset.range (c.rows - 1)).erase w.earlier, mass j) ≤ real otherCap)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hmodel : ScalarTerminalMixedRows 5 420 28 D a mass) (hnonneg : ∀ j, 0 ≤ mass j)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ bandBaseline 5 := by
  rcases w with ⟨i, r, h, stop, large, small⟩
  have hfloor := band5Terminal_floor hc ha hlo hhi
  simp only [Band5TerminalWord.checkWithOtherThrough27, Bool.and_eq_true, Nat.blt_eq] at hwc
  obtain ⟨⟨⟨⟨hi, hword⟩, hstop⟩, hcost⟩, hclose⟩ := hwc
  have ⟨hr, hh, hw⟩ : 0 < r ∧ 0 < h ∧ 0 < real c.width := by
    simp only [terminalWordOK, Bool.and_eq_true] at hclose
    exact ⟨(positive_coefficient hclose.1.1).1, (positive_coefficient hclose.1.2).1,
      (positive_coefficient hclose.1.2).2⟩
  have hcheck := lt_real hword
  simp only [real_add, real_nsmul, real_tsub, real_top] at hcheck
  rw [show real (NQ.ofNat 1) = 1 by norm_num [real, NQ.val_ofNat]] at hcheck
  have hheight (j : ℕ) : bandJoin 5 - j * a ≤ max (bandJoin 5 - j * real c.lo) 0 :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _).trans (le_max_left _ _)
  have hbudget : (r : ℝ) * (bandJoin 5 - i * a) + h * (bandJoin 5 - (c.rows - 1 : ℕ) * a) < 1 + a :=
    ((add_le_add (mul_le_mul_of_nonneg_left (hheight i) (by positivity))
      (mul_le_mul_of_nonneg_left (hheight (c.rows - 1)) (by positivity))).trans_lt hcheck).trans_le
        (by linarith only [hlo])
  have hwidth : bandJoin 5 - ⌊bandJoin 5 / a⌋₊ * a ≤ real c.width := by
    rw [hfloor, Band5TerminalCell.width, real_tsub, real_top, real_nsmul]
    exact hheight c.rows
  have hi' : i < ⌊bandJoin 5 / a⌋₊ - 1 := by rw [hfloor]; omega
  have hbudgets := hmodel.word_le_frozen (i := i) (r := r) (u := h)
    ha hhi hw hwidth hi' hr hh (by rwa [hfloor]) (fun d j j' hd _ hdm hj hj' hrank => by
      have hd₂ : 2 ≤ d := by
        by_contra! hn
        have h1 : d = 1 := by omega
        exact hdm (h1.symm ▸ one_dvd 420)
      exact terminalCostsOK_sound hcost hstop hr hh hd₂ hdm hj hj'
        (by simpa only [terminalEvenSaving_eq] using hrank))
  have hrow (i : ℕ) (hi : i < c.rows) := band5_frozen_row_le_through27 hc ha hlo hhi hm hi
  have hcell := terminalWordOK_sound hclose (hnonneg i) (hnonneg (c.rows - 1))
    (hrow i (by omega)) hcap hother
    (by simpa only [hfloor, mul_div_assoc, mul_assoc] using hbudgets)
  have hlast : c.rows - 1 ∈ Finset.range c.rows := Finset.mem_range.mpr (by omega)
  have herase : (Finset.range c.rows).erase (c.rows - 1) = Finset.range (c.rows - 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hie : i ∈ Finset.range (c.rows - 1) := Finset.mem_range.mpr (by omega)
  have hsum₁ := (Finset.range c.rows).sum_erase_add mass hlast
  have hsum₂ := (Finset.range (c.rows - 1)).sum_erase_add mass hie
  rw [herase] at hsum₁
  rw [hfloor, ← real_baseline]
  linarith only [hcell, hsum₁, hsum₂]

/-- The other rows may be bounded separately by their frozen caps. -/
theorem band5_terminal_word_le_through27_of_lastCap {c : Band5TerminalCell} {fixed : Bool}
    {w : Band5TerminalWord} {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} {cap : NQ} (hc : c.check = true)
    (hwc : w.checkWithLastThrough27 c fixed cap = true) (hcap : mass (c.rows - 1) ≤ real cap)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hmodel : ScalarTerminalMixedRows 5 420 28 D a mass) (hnonneg : ∀ j, 0 ≤ mass j)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
      (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ bandBaseline 5 := by
  exact band5_terminal_word_le_through27_of_caps hc hwc hcap
    (band5FrozenOtherSumThrough27_sound (fun _ hj =>
      band5_frozen_row_le_through27 hc ha hlo hhi hm hj)) ha hlo hhi hmodel hnonneg hm

/-- The frozen profile supplies the terminal cap of a checked word. -/
theorem band5_terminal_word_le_through27 {c : Band5TerminalCell} {fixed : Bool} {w : Band5TerminalWord}
    {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} (hc : c.check = true) (hwc : w.checkThrough27 c fixed = true)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hmodel : ScalarTerminalMixedRows 5 420 28 D a mass) (hnonneg : ∀ j, 0 ≤ mass j)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ bandBaseline 5 := by
  have hrows : 0 < c.rows := by
    simp only [Band5TerminalCell.check, Bool.and_eq_true, Nat.blt_eq] at hc
    exact hc.1.1.1
  exact band5_terminal_word_le_through27_of_lastCap hc hwc
    (band5_frozen_row_le_through27 hc ha hlo hhi hm (by omega)) ha hlo hhi hmodel hnonneg hm

end Erdos361
