module

public import Erdos361.Certificates.LowBandsResidual.Band6PairCells
import all Erdos361.Certificates.LowBandsResidual.CellSound
import Erdos361.Certificates.BandsCoupled.CellSound
import Erdos361.Certificates.BandsScalar.ProfileSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict affine budgets for pair cells in the sixth band -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual Certificates.BandsScalar
open Certificates.BandsCoupled (Spec gridUp mixedBound halfBound)

/-- Recheck only the three terminal alternatives at the specified budget. -/
def outerLowPairCheck (budget : NQ) (p : Profile) (b : Branch) (c : WordCell) : Bool :=
  closesLE (top p.index) budget b.cap b.strip (wordCoeff p b.cap c.cell c.word) c.cell

/-- Retain the certified row count, densities and mixed word while
checking the affine terminal bounds against a smaller budget. -/
theorem outer_low_pair {budget : NQ} {m q : ℕ} {p : Profile} {b : Branch} {c : WordCell}
    (hp : profileOK p = true) (hk : 2 ≤ p.index)
    (hok : wordCellOK m (halfBound q) p b c = true)
    (hclose : outerLowPairCheck budget p b c = true) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel p.index a (profileSmall p) (profileLarge p) (real b.cap) (real b.strip)
      mass)
    (hmix : ScalarMixedRows p.index m (halfBound q) a mass) :
    (∑ i ∈ Finset.range ⌊bandJoin p.index / a⌋₊, mass i) ≤ real budget := by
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
        · exact BandsCoupled.word_enum (k := q) ha (hgrid _ (by omega)) (hgrid _ h2M)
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
  unfold outerLowPairCheck at hclose
  have hcl := closesLE_sound hlowQ hhighQ hclose
  rw [real_top, map_realCap_terminalCaps b.cap b.strip c.cell.small
    c.cell.large c.cell.tail _ _ _ hsm hlg htl] at hcl
  refine sum_scalarRows_le_of_bounds hk hl₀ ha hlo.le hhi hP hL hm hM hbefore ?_
  dsimp only
  rw [hfloor]
  exact hcl

private def sixPairBudget : NQ := (NQ.ofFrac 1 56).tsub (NQ.ofFrac 1 1000000000)

set_option maxHeartbeats 0 in
private theorem six_pair_checks (fixed : Bool) :
    (band6PairCells fixed).all (outerLowPairCheck sixPairBudget profile6
      (band6PairBranch fixed)) = true := by
  cases fixed <;> decide +kernel

/-- Each recorded pair cell saves at least one billionth of the target scale. -/
theorem outer_low_six_pairs (fixed : Bool) {c : WordCell} (hc : c ∈ band6PairCells fixed)
    {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (hmix : ScalarMixedRows 6 420 32 a mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i) ≤ 1 / 56 - 1 / 1000000000 := by
  have hbudget : real sixPairBudget = 1 / 56 - 1 / 1000000000 := by
    norm_num [sixPairBudget, real, NQ.val_tsub, NQ.val_ofFrac]
  rw [← hbudget]
  exact outer_low_pair (q := 17) profile6_ok (by decide) (band6PairCells_checked fixed hc)
    (List.all_eq_true.mp (six_pair_checks fixed) c hc) ha hlo hhi hnn hm hmix

end Erdos361.Reciprocal
