module

public import Erdos361.Certificates.LowBandsResidual.Band6TerminalSlots
public import Erdos361.UpperBound.Outer.LowBands.Band6TerminalCover
import Erdos361.Certificates.BandsCoupled.CellSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Applying the band-six frozen slot bounds -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real profileOK_sound)
open Certificates.BandsCoupled (real_divNat real_nonneg)

/-- A checked cell's scalar model bounds each row by its computed frozen cap. -/
theorem band6_frozen_row_le {c : Band6TerminalCell} {fixed : Bool} {a : ℝ} {mass : ℕ → ℝ}
    (hc : c.check = true) (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass) {i : ℕ} (hi : i < c.rows) :
    mass i ≤ real (band6FrozenRowCap c fixed i) := by
  have hf := band6Terminal_floor hc ha hlo hhi
  have htop : (0 : ℝ) < bandJoin 6 := by norm_num [bandJoin, bandBaseline]
  have htop_lt : bandJoin 6 < 1 := by norm_num [bandJoin, bandBaseline]
  have hrows : (c.rows : ℝ) * a ≤ bandJoin 6 := by
    have h := Nat.floor_le (show 0 ≤ bandJoin 6 / a by positivity)
    rwa [hf, le_div_iff₀ ha] at h
  have hrowsLo : (c.rows : ℝ) * real c.lo ≤ bandJoin 6 :=
    (mul_le_mul_of_nonneg_left hlo.le (by positivity)).trans hrows
  have hl : 0 < real c.lo := by
    simp only [Band6TerminalCell.check, Bool.and_eq_true] at hc
    have hlow := le_real hc.1.1.1.2
    rw [real_divNat, show real (NQ.ofFrac 9 56) = bandJoin 6 by
      norm_num [real, NQ.val_ofFrac, bandJoin, bandBaseline]] at hlow
    exact (div_pos htop (by positivity)).trans_le hlow
  have hheight : 0 < bandJoin 6 - (i : ℝ) * a := by
    have hi' : (i : ℝ) < c.rows := by exact_mod_cast hi
    linarith only [hrows, mul_lt_mul_of_pos_right hi' ha]
  have hheight_le : bandJoin 6 - (i : ℝ) * a ≤ bandJoin 6 - (i : ℝ) * real c.lo :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _
  have hheight₀ := hheight.trans_le hheight_le
  let p := scalarArity a (bandJoin 6 - i * a)
  let q := scalarArity (real c.lo) (bandJoin 6 - i * real c.lo)
  have hpq : q ≤ p := scalarArity_mono hl.le hlo.le hheight hheight_le
  obtain ⟨hP, hL, _⟩ := profileOK_sound profile6_ok
  have hp : residualSmall6 p ≤ residualSmall6 q := hP hpq
  have hlarge : residualLarge6 p ≤ residualLarge6 q := hL hpq
  obtain ⟨hp₀, hlarge₀, _⟩ := residual6_caps_nonneg p
  have hcap₀ := real_nonneg (band6TopCap fixed)
  have hhi₀ := ha.le.trans hhi
  have hden₀ : 0 ≤ scalarDensity residualSmall6 residualLarge6 (real (band6TopCap fixed)) p :=
    le_min (hlarge₀.trans (le_max_right _ _)) hcap₀
  have hden :
      scalarDensity residualSmall6 residualLarge6 (real (band6TopCap fixed)) p ≤
        scalarDensity residualSmall6 residualLarge6 (real (band6TopCap fixed)) q :=
    min_le_min_right _ (max_le_max (div_le_div_of_nonneg_right hp (by norm_num)) hlarge)
  have hordinary₀ := scalarRowModel_le_density ha (fun h => (residual6_caps_nonneg h).2)
    hm (by rwa [hf])
  change mass i ≤ a * scalarDensity residualSmall6 residualLarge6 (real (band6TopCap fixed)) p at hordinary₀
  have hordinary := (hordinary₀.trans (mul_le_mul_of_nonneg_right hhi hden₀)).trans
    (mul_le_mul_of_nonneg_left hden hhi₀)
  by_cases hilast : i = c.rows - 1
  · rw [hilast, real_band6FrozenRowCap_last (by rw [← hilast]; linarith only [hheight₀])]
    rw [← hilast]
    refine le_min hordinary ?_
    have hlast := hm.2 (show 0 < ⌊bandJoin 6 / a⌋₊ by rw [hf]; omega)
    rw [hf, ← hilast] at hlast
    let w := bandJoin 6 - c.rows * a
    have hw : w ≤ real c.width := by
      rw [real_band6_width hrowsLo]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _
    have hw₀ := real_nonneg c.width
    have hq : 0 < q := by
      have hle : 1 ≤ ⌊1 / (bandJoin 6 - (i : ℝ) * real c.lo)⌋₊ := by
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
    change scalarLast residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) a w p ≤ _
    unfold scalarLast
    exact min_le_min
      (min_le_min hw (max_le_max
        (min_le_min (div_le_div_of_nonneg_right hsmallA (by norm_num)) hsmallW)
        (max_le_max hlargeW htail)))
      (min_le_min (mul_le_mul_of_nonneg_right hw (real_nonneg _))
        (mul_le_mul_of_nonneg_right hhi hcap₀))
  · rw [real_band6FrozenRowCap_before hilast (by linarith only [hheight₀])]
    exact hordinary

/-- Each recorded terminal-priority interval bounds the complete row sum
for either top alternative using the two physical row models. -/
theorem band6Terminal_cell_le {c : Band6TerminalCell} (hc : c ∈ band6TerminalCells)
    {fixed : Bool} {a : ℝ} {D : ℕ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi) (hnonneg : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (hmodel : ScalarTerminalMixedRows 6 420 32 D a mass) :
    ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 := by
  have hcOK := List.all_eq_true.mp band6TerminalCells_checked.2 c hc
  have hf := band6Terminal_floor hcOK ha hlo hhi
  have hrow := fun i hi => band6_frozen_row_le hcOK ha hlo hhi hm (i := i) hi
  have hslots := band6TerminalCells_slotsOK hc fixed
  have hbranch : (cond fixed c.fixed c.diverging) = c.diverging ∨
      (cond fixed c.fixed c.diverging) = c.fixed := by cases fixed <;> simp
  have hgood := band6TerminalCells_branch_checked hc hbranch
  cases hb : cond fixed c.fixed c.diverging with
  | plain cap =>
    rw [hb] at hslots hgood
    rw [hf]
    have hbase : real (NQ.ofFrac 1 56) = 1 / 56 := by norm_num [real, NQ.val_ofFrac]
    exact (band6_plain_slots_le hslots hrow).trans (hbase ▸ le_real hgood)
  | word i r h rest L R large small =>
    rw [hb] at hslots hgood hbranch
    simp only [Band6TerminalBranch.check, Bool.and_eq_true, Nat.blt_eq] at hgood
    have hi := hgood.1.1.1
    obtain ⟨hX, hY, hrest⟩ := band6_word_slots_le (by omega) (by omega) hslots hrow
    have herase : (Finset.range c.rows).erase (c.rows - 1) = Finset.range (c.rows - 1) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    exact band6Terminal_word_sum_le hc hbranch ha hlo hhi hmodel hnonneg hX hY
      (by rwa [herase])
  | donor =>
    rw [hb] at hgood
    simp [Band6TerminalBranch.check] at hgood

end Erdos361
