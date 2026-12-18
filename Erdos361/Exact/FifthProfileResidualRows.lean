module

public import Erdos361.Exact.FifthProfileResidualData
public import Erdos361.Exact.FifthProfileResidualChecks
public import Erdos361.UpperBound.Outer.LowBands.Band5Through27.ScalarModels
public import Erdos361.UpperBound.Outer.LowBands.MixedRows
import all Erdos361.UpperBound.Outer.LowBands.Band5Through27.Middle
import all Erdos361.UpperBound.Outer.LowBands.Band5Through27.Terminal
import all Erdos361.Certificates.LowBandsResidual.WordThreshold
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.Bands.Sampling
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Erdos361.Certificates.BandsScalar.ProfileSound
import Erdos361.Exact.FifthProfileResidualTiny
import Erdos361.Exact.FifthProfileResidualExceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict total mass from the corrected fifth-band rows -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual Certificates.BandsScalar
open Certificates.BandsCoupled (Spec gridUp mixedBound lt_real real_add real_nsmul real_tsub)
open Certificates.LowBandsDense (Support)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The correction cutoff is fixed before passing to the limit.
Only the term proportional to the join survives. -/
theorem fifth_residual_limit (D : FifthProfileData U S P a s) {q : ℝ} {K : ℕ}
    (hq : q + 4 / 21 / K < 1 / 42)
    (hrows : ∀ᶠ n : ℕ in U,
      let x := leastPositive (S n)
      ∑ i ∈ Finset.range ⌊bandJoin 5 / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass (S n) 5 n x ⌊bandJoin 5 * n⌋₊ K i ≤ q) : False := by
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hj := D.hj
  rw [← hjoin] at hj hq
  apply hq.not_ge
  refine hj.trans (profile_le_of_eventually_card_le (C := K) D.hP.toIsProfile ?_)
  filter_upwards [D.hx, D.hP.le_atTop (eventually_gt_atTop 0), hrows] with n hx hn hsum
  let x := leastPositive (S n)
  let E := ⌊bandJoin 5 * n⌋₊
  have hxS : x ∈ S n := leastPositive_mem hx
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy₀, hy⟩
  have h := sum_bandRowMass_le_corrected (S := S n) (k := 5) (E := E) (D := K) hn hx
  dsimp only at h hsum
  rw [sum_bandRowMass_eq (k := 5) hn hx hxS hmin le_rfl] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h' := h.trans (add_le_add (add_le_add hsum le_rfl) le_rfl)
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm (q + bandJoin 5 / K)] at h'
  exact h'

/-- The closing checks are affine in the spacing. Use the tighter
endpoint budget after replacing the two densities by the word cost. -/
private theorem fifth_residual_pair {m J : ℕ} {p : Profile} {b : Branch} {c : WordCell}
    (hp : profileOK p = true) (hk : 2 ≤ p.index)
    (hok : wordCellOK m J p b c = true)
    (hclose : closesLE (top p.index) fifthBudget b.cap b.strip
      (wordCoeff p b.cap c.cell c.word) c.cell = true) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel p.index a (profileSmall p) (profileLarge p) (real b.cap) (real b.strip)
      mass)
    (hmix : ScalarMixedRows p.index m J a mass) :
    (∑ i ∈ Finset.range ⌊bandJoin p.index / a⌋₊, mass i) ≤ real fifthBudget := by
  obtain ⟨hP, hL, -⟩ := profileOK_sound hp
  simp only [wordCellOK, Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hrows, hwidth⟩, hlow⟩, hhigh⟩, hfrozen⟩, hword⟩, -⟩ := hok
  have hl₀ : 0 ≤ real c.cell.lo := BandsCoupled.real_nonneg _
  have hhighQ : c.cell.rows * c.cell.hi.val ≤ (top p.index).val := by
    simpa [NQ.val_nsmul] using (NQ.le_iff _ _).mp hhigh
  have hhighR : (c.cell.rows : ℝ) * real c.cell.hi ≤ bandJoin p.index := by
    rw [← real_top]
    unfold real
    exact_mod_cast hhighQ
  have hlowQ : c.cell.rows * c.cell.lo.val ≤ (top p.index).val :=
    (mul_le_mul_of_nonneg_left ((NQ.lt_iff _ _).mp hwidth).le (Nat.cast_nonneg _)).trans hhighQ
  have hlowR := le_real hlow
  simp only [real, NQ.val_divNat, Rat.cast_div] at hlowR
  push_cast at hlowR
  change real (top p.index) / ((c.cell.rows : ℝ) + 1) ≤ real c.cell.lo at hlowR
  rw [real_top] at hlowR
  set t := bandJoin p.index
  -- the row count is constant on the cell
  have hfloor : ⌊t / a⌋₊ = c.cell.rows := by
    have ht : 0 ≤ t := by unfold t bandJoin bandBaseline; positivity
    rw [Nat.floor_eq_iff (div_nonneg ht ha.le)]
    refine ⟨(le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)).trans
      hhighR), (div_lt_iff₀ ha).mpr ?_⟩
    have h := (div_lt_iff₀ (by positivity)).mp (hlowR.trans_lt hlo)
    linarith only [h, mul_comm a ((c.cell.rows : ℝ) + 1)]
  obtain ⟨hcoeff, hsm, hlg, htl⟩ := frozenOK_sound hfrozen
  have hM : 0 < ⌊t / a⌋₊ := hfloor ▸ hrows
  -- each nonterminal row is below its frozen density
  have hrow (i : ℕ) (hi : i + 1 < c.cell.rows) :
      mass i ≤ a * real (frozenDensity p b.cap c.cell.lo i) := by
    have hiR : (i : ℝ) * real c.cell.lo ≤ t := by
      have : (i : ℝ) ≤ c.cell.rows := by exact_mod_cast (show i ≤ c.cell.rows by omega)
      nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.cell.rows)]
    rw [real_frozenDensity hiR]
    exact mass_le_frozenDensity hl₀ ha hlo.le hP hL hm (by rw [hfloor]; exact hi)
  have hsumv : ∑ i ∈ Finset.range (c.cell.rows - 1),
      real (frozenDensity p b.cap c.cell.lo i) = real c.cell.coeff := by
    rw [← hcoeff]
    unfold scalarCellCoeff
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hiR : (i : ℝ) * real c.cell.lo ≤ t := by
      have : (i : ℝ) ≤ c.cell.rows := by exact_mod_cast (show i ≤ c.cell.rows by omega)
      nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.cell.rows)]
    exact real_frozenDensity hiR
  -- the nonterminal rows are below the coefficient of the cell
  have hbefore : ∑ i ∈ Finset.range (⌊t / a⌋₊ - 1), mass i ≤
      a * real (wordCoeff p b.cap c.cell c.word) := by
    rw [hfloor]
    cases hw : c.word with
    | nil =>
      rw [wordCoeff, ← hsumv, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => hrow i (by have := Finset.mem_range.mp hi; omega)
    | cons w ws =>
      rw [hw] at hword
      simp only [wordLE, Bool.and_eq_true, Nat.blt_eq] at hword
      obtain ⟨⟨⟨⟨⟨⟨h12, h2M⟩, hr⟩, hu⟩, hbud⟩, hord⟩, htail⟩ := hword
      -- the word is within its budget at every scale of the cell
      have hbudR : (w.r : ℝ) * (t - w.first * a) + w.u * (t - w.second * a) < 1 + a := by
        have h := real_lt_of_lt hbud
        simp only [BandsCoupled.real_add, BandsCoupled.real_nsmul, BandsCoupled.real_tsub,
          real_top] at h
        have h₁ : (w.r : ℝ) * (t - w.first * a) ≤
            w.r * max (t - w.first * real c.cell.lo) 0 :=
          mul_le_mul_of_nonneg_left ((sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le
            (Nat.cast_nonneg _)) t).trans (le_max_left _ _)) (Nat.cast_nonneg _)
        have h₂ : (w.u : ℝ) * (t - w.second * a) ≤
            w.u * max (t - w.second * real c.cell.lo) 0 :=
          mul_le_mul_of_nonneg_left ((sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le
            (Nat.cast_nonneg _)) t).trans (le_max_left _ _)) (Nat.cast_nonneg _)
        have h₃ : real (NQ.ofNat 1) = 1 := by simp [real, NQ.val_ofNat]
        rw [h₃] at h
        linarith
      obtain ⟨d, j, j', hd, hdm, hj, hjd, hj', hj'd, hrank, hX, hY, hhalf⟩ :=
        hmix w.first w.second w.r w.u h12 (by rw [hfloor]; exact h2M) hr hu hbudR
      have hgrid (i : ℕ) (hi : i + 1 < c.cell.rows) : mass i ≤
          a * (gridUp (frozenDensity p b.cap c.cell.lo i) : ℝ) / BandsCoupled.grid := by
        rw [mul_div_assoc]
        exact (hrow i hi).trans (mul_le_mul_of_nonneg_left (BandsCoupled.real_le_gridUp _)
          ha.le)
      have hcap (i : ℕ) (hi : i + 1 < c.cell.rows) (j₁ : ℕ) :
          mass i ≤ a * (Spec.scalar b.cap b.strip).dens d j₁ := by
        have hiR : (i : ℝ) * real c.cell.lo ≤ t := by
          have : (i : ℝ) ≤ c.cell.rows := by exact_mod_cast (show i ≤ c.cell.rows by omega)
          nlinarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) c.cell.rows)]
        have h := hrow i hi
        rw [real_frozenDensity hiR] at h
        exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
      have hpair : mass w.first + mass w.second ≤ a * (w.bound : ℝ) / BandsCoupled.grid := by
        rcases lt_or_ge d mixedBound with hdo | hdo
        · exact BandsCoupled.word_enum_of_threshold (J := J) ha (hgrid _ (by omega)) (hgrid _ h2M)
            (hnn _) (hnn _) hr hu hj hj' hrank hX hY hd hdm hjd hj'd hhalf
            (fun j₁ _ _ => hcap _ (by omega) j₁) (fun j₂ _ _ => hcap _ h2M j₂) hdo hord
        · exact BandsCoupled.word_tail ha (hgrid _ (by omega)) (hgrid _ h2M) (hnn _) (hnn _)
            hr hu hj hj' hrank hX hY hdo htail
      have hsplit := sum_le_of_pair (M := c.cell.rows - 1) (f := mass)
        (g := fun i => a * real (frozenDensity p b.cap c.cell.lo i)) h12 (by omega)
        (fun i hi => hrow i (by omega)) hpair
      rw [← Finset.mul_sum, hsumv] at hsplit
      refine hsplit.trans ?_
      simp only [wordCoeff, BandsCoupled.real_add, BandsCoupled.real_tsub, BandsCoupled.real_gq]
      set v₁ := real (frozenDensity p b.cap c.cell.lo w.first)
      set v₂ := real (frozenDensity p b.cap c.cell.lo w.second)
      have h₁ := le_max_left (real c.cell.coeff - v₁) 0
      have h₂ := le_max_left (max (real c.cell.coeff - v₁) 0 - v₂) 0
      have h₃ := mul_le_mul_of_nonneg_left (show real c.cell.coeff - v₁ - v₂ ≤
        max (max (real c.cell.coeff - v₁) 0 - v₂) 0 by linarith) ha.le
      rw [mul_add, mul_div_assoc]
      linarith
  have hcl := closesLE_sound hlowQ hhighQ hclose
  rw [real_top, map_realCap_terminalCaps b.cap b.strip c.cell.small
    c.cell.large c.cell.tail _ _ _ hsm hlg htl] at hcl
  refine sum_scalarRows_le_of_bounds hk hl₀ ha hlo.le hhi hP hL hm hM hbefore ?_
  dsimp only
  rw [hfloor]
  exact hcl

/-- The physical mixed-row model supplies the three terminal budgets for a checked word. -/
private theorem fifth_residual_terminal {c : Band5TerminalCell} {fixed : Bool} {w : Band5TerminalWord}
    {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} {otherCap : NQ} (hc : c.check = true)
    (hwc : w.checkWithOtherThrough27 c fixed
      (band5FrozenRowCapThrough27 c fixed (c.rows - 1)) otherCap = true)
    (hclose : fifthTerminal c fixed w otherCap = true)
    (hother : (∑ j ∈ (Finset.range (c.rows - 1)).erase w.earlier, mass j) ≤ real otherCap)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hmodel : ScalarTerminalMixedRows 5 420 28 D a mass) (hnonneg : ∀ j, 0 ≤ mass j)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ real fifthBudget := by
  rcases w with ⟨i, r, h, stop, large, small⟩
  have hfloor := band5Terminal_floor hc ha hlo hhi
  simp only [Band5TerminalWord.checkWithOtherThrough27, Bool.and_eq_true, Nat.blt_eq] at hwc
  obtain ⟨⟨⟨⟨hi, hword⟩, hstop⟩, hcost⟩, -⟩ := hwc
  unfold fifthTerminal at hclose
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
    (hrow i (by omega)) (hrow (c.rows - 1) (by omega)) hother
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
  rw [hfloor]
  linarith only [hcell, hsum₁, hsum₂]

/-- Outside the two ranges controlled by a shorter prefix, every
checked cell gives the same strict upper bound on total mass. -/
private theorem fifth_residual_checked {c : Band5Cell27} {fixed : Bool} {a : ℝ}
    {K : ℕ} {mass : ℕ → ℝ} (hc : c.check fixed = true) (hs : fifthCheck fixed c = true)
    (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hout : ¬ (5 / 84 ≤ a ∧ a ≤ 1 / 16 ∨ 5 / 63 ≤ a ∧ a ≤ 2 / 21))
    (hnonneg : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass)
    (ht : ScalarTerminalMixedRows 5 420 28 K a mass)
    (hx : ScalarMixedRows 5 420 28 a mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ real fifthBudget := by
  cases hp : c.proof with
  | plain =>
    simp only [Band5Cell27.check, fifthCheck, hp, Bool.and_eq_true] at hc hs
    rw [band5Terminal_floor hc.1 ha hlo hhi]
    exact (band5FrozenRowSumThrough27_sound
      (fun _ hi => band5_frozen_row_le_through27 hc.1 ha hlo hhi hm hi)).trans (le_real hs)
  | terminal w =>
    simp only [Band5Cell27.check, fifthCheck, hp, Bool.or_eq_true, Bool.and_eq_true] at hc hs
    rcases hs with h | ⟨⟨hf, hl⟩, hr⟩
    · exact fifth_residual_terminal hc.1 hc.2 h
        (band5FrozenOtherSumThrough27_sound
          (fun _ hi => band5_frozen_row_le_through27 hc.1 ha hlo hhi hm hi))
        ha hlo hhi ht hnonneg hm
    have he : fixed = false := by cases fixed <;> first | rfl | contradiction
    subst fixed
    have hl' := (le_real hl).trans_lt hlo
    have hr' := hhi.trans (le_real hr)
    norm_num [real, NQ.val_ofFrac] at hl' hr'
    rw [show real fifthBudget = 238095 / 10000000 by norm_num [real, fifthBudget, NQ.val_ofFrac]]
    exact fifth_residual_exceptional ha hl' hr' ht hnonneg hm
  | pair coeff small large tail choices words =>
    simp only [Band5Cell27.check, fifthCheck, hp, Bool.and_eq_true] at hc hs
    exact fifth_residual_pair (J := 28) profile5Through27_ok (by decide) hc.2 hs ha hlo hhi hnonneg hm hx
  | pairs words =>
    simp only [Band5Cell27.check, fifthCheck, hp, Bool.and_eq_true] at hc hs
    have hsum := band5_word_cover_le_through27 hc.1 hc.2.1 ha hlo hhi hnonneg hm hx
      (fun _ hi => List.mem_range.mp hi)
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hsum
    rw [band5Terminal_floor hc.1 ha hlo hhi]
    exact hsum.trans (le_real hs)
  | mixedTerminal w words =>
    simp only [Band5Cell27.check, fifthCheck, hp, Bool.and_eq_true] at hc hs
    have hsum := band5_word_cover_le_through27 hc.1 hc.2.1 ha hlo hhi hnonneg hm hx
      (fun _ hi => (List.mem_range.mp (List.mem_filter.mp hi).1).trans_le (Nat.sub_le _ _))
    have hslots : (band5TerminalSlots27 c.cell w).toFinset =
        (Finset.range (c.cell.rows - 1)).erase w.earlier := by
      ext i
      simp [band5TerminalSlots27, ← Bool.not_eq_true, Nat.beq_eq, and_comm]
    have hnslots : (band5TerminalSlots27 c.cell w).Nodup := List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnslots, hslots] at hsum
    exact fifth_residual_terminal hc.1 hc.2.2 hs hsum ha hlo hhi ht hnonneg hm
  | donor _ _ =>
    simp only [fifthCheck, hp, Bool.or_eq_true, Bool.and_eq_true] at hs
    exfalso
    apply hout
    rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · left
      have h := (le_real hl).trans hlo.le
      have h' := hhi.trans (le_real hr)
      norm_num [real, NQ.val_ofFrac] at h h'
      exact ⟨h, h'⟩
    · right
      have h := (le_real hl).trans hlo.le
      have h' := hhi.trans (le_real hr)
      norm_num [real, NQ.val_ofFrac] at h h'
      exact ⟨h, h'⟩

/-- The physical hypotheses supply the ordinary, mixed and terminal
row models simultaneously, for either top alternative. -/
theorem fifth_residual_rows {S : AddSubmonoid ℕ} {n x d K : ℕ} (fixed : Bool)
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hmiss : n ∉ S) (hK : 1 ≤ K) (hdiv : 420 ∣ n)
    (hsparse : SparsePhases S n x ⌊bandJoin 5 * n⌋₊ 28)
    (hd : 52 ≤ d) (hdx : d ∣ x) (htop : Support d 5 (rowResidues S d ⌊bandJoin 5 * n⌋₊))
    (hdn : ¬ d ∣ n) (hcase : if fixed then d < K else K ≤ d)
    (hu : (x : ℝ) / n < 5 / 63)
    (hout : ¬ (5 / 84 ≤ (x : ℝ) / n ∧ (x : ℝ) / n ≤ 1 / 16))
    (hcover : ∀ {a : ℝ}, 1 / 672 < a → a ≤ 2 / 21 →
      ∃ c : Band5Cell27, real c.cell.lo < a ∧ a ≤ real c.cell.hi ∧ c.check fixed = true ∧
        fifthCheck fixed c = true) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / ((x : ℝ) / n)⌋₊,
      correctedBandRowMass S 5 n x ⌊bandJoin 5 * n⌋₊ K i ≤ 238095 / 10000000 := by
  have ha : 0 < (x : ℝ) / n := by positivity
  obtain ⟨hm, ht⟩ := band5_scalarModels_through27 fixed hn hx hxS hmin hmiss hK hdiv hsparse
    hd hdx htop hdn hcase
  have hmix := scalarMixedRows_of_physical (k := 5) (D := K) hn hx hxS hmiss hdiv
    le_rfl le_rfl hsparse
  rcases le_or_gt ((x : ℝ) / n) (1 / 672) with h | h
  · exact fifth_profile_residual_tiny fixed ha h (fun _ => le_max_left _ _) hm hmix
  obtain ⟨c, hlo, hhi, hc, hs⟩ := hcover h (hu.le.trans (by norm_num))
  rw [show (238095 : ℝ) / 10000000 = real fifthBudget by norm_num [real, fifthBudget, NQ.val_ofFrac]]
  exact fifth_residual_checked hc hs ha hlo hhi
    (fun h => hout (h.resolve_right (fun h' => hu.not_ge h'.1)))
    (fun _ => le_max_left _ _) hm ht hmix

end Erdos361.Reciprocal
