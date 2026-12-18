module

public import Erdos361.Certificates.LowBandsResidual.Band5Cells
public import Erdos361.UpperBound.Outer.LowBands.Band5TerminalCover
import Erdos361.Certificates.BandsCoupled.CellSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Two disjoint words on nine band-five rows -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real real_top real_baseline real_sumQ profileOK_sound)
open Certificates.BandsCoupled (Word Spec gq grid gridUp mixedBound lt_real real_nonneg
  real_add real_mul real_nsmul real_tsub real_gq)

private theorem band5_pair_le {c : Band5TerminalCell} {fixed : Bool} {w : Word} {a : ℝ}
    {mass : ℕ → ℝ}
    (hw : wordLE 420 38 profile5 (band5TopCap fixed) (band5StripCap fixed) c.pairGeometry w = true)
    (hf : ⌊bandJoin 5 / a⌋₊ = c.rows) (ha : 0 < a) (hlo : real c.lo < a)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5 residualLarge5 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) (hmix : ScalarMixedRows 5 420 38 a mass) :
    mass w.first + mass w.second ≤ a * real (gq w.bound) := by
  have ht₀ : 0 < bandJoin 5 := by norm_num [bandJoin, bandBaseline]
  have hrows : (c.rows : ℝ) * a ≤ bandJoin 5 := by
    have h := Nat.floor_le (div_nonneg ht₀.le ha.le)
    rwa [hf, le_div_iff₀ ha] at h
  obtain ⟨hP, hL, _⟩ := profileOK_sound profile5_ok
  have hrow (i : ℕ) (hi : i + 1 < c.rows) :
      mass i ≤ a * real (frozenDensity profile5 (band5TopCap fixed) c.lo i) := by
    have hiR : (i : ℝ) ≤ c.rows := by exact_mod_cast (show i ≤ c.rows by omega)
    have hx : (i : ℝ) * real c.lo ≤ bandJoin 5 :=
      (mul_le_mul hiR hlo.le (real_nonneg _) (by positivity)).trans hrows
    rw [real_frozenDensity (p := profile5) hx]
    exact mass_le_frozenDensity (real_nonneg _) ha hlo.le hP hL hm (by rwa [hf])
  simp only [wordLE, Band5TerminalCell.pairGeometry, Bool.and_eq_true, Nat.blt_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨h12, h2M⟩, hr⟩, hu⟩, hbud⟩, hord⟩, htail⟩ := hw
  have hbudget : (w.r : ℝ) * (bandJoin 5 - w.first * a) +
      w.u * (bandJoin 5 - w.second * a) < 1 + a := by
    have h := lt_real hbud
    simp only [real_add, real_nsmul, real_tsub, real_top, show profile5.index = 5 from rfl] at h
    have hgeom (i : ℕ) : bandJoin 5 - i * a ≤ max (bandJoin 5 - i * real c.lo) 0 :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (Nat.cast_nonneg i)) _).trans (le_max_left _ _)
    rw [show real (NQ.ofNat 1) = 1 by simp [real, NQ.val_ofNat]] at h
    linarith only [h, hlo, mul_le_mul_of_nonneg_left (hgeom w.first) (Nat.cast_nonneg w.r),
      mul_le_mul_of_nonneg_left (hgeom w.second) (Nat.cast_nonneg w.u)]
  obtain ⟨d, j, j', hd, hdm, hj, hjd, hj', hj'd, hrank, hX, hY, hhalf⟩ :=
    hmix w.first w.second w.r w.u h12 (by rwa [hf]) hr hu hbudget
  have hgrid (i : ℕ) (hi : i + 1 < c.rows) : mass i ≤
      a * (gridUp (frozenDensity profile5 (band5TopCap fixed) c.lo i) : ℝ) / grid := by
    rw [mul_div_assoc]
    exact (hrow i hi).trans (mul_le_mul_of_nonneg_left
      (Certificates.BandsCoupled.real_le_gridUp _) ha.le)
  have hcap (i : ℕ) (hi : i + 1 < c.rows) (j₁ : ℕ) :
      mass i ≤ a * (Spec.scalar (band5TopCap fixed) (band5StripCap fixed)).dens d j₁ := by
    have hiR : (i : ℝ) ≤ c.rows := by exact_mod_cast (show i ≤ c.rows by omega)
    have hx : (i : ℝ) * real c.lo ≤ bandJoin 5 :=
      (mul_le_mul hiR hlo.le (real_nonneg _) (by positivity)).trans hrows
    have h := hrow i hi
    rw [real_frozenDensity (p := profile5) hx] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  rw [real_gq, ← mul_div_assoc]
  rcases lt_or_ge d mixedBound with hdo | hdo
  · exact Certificates.BandsCoupled.word_enum (k := 20)
      ha (hgrid _ (by omega)) (hgrid _ h2M) (hnn _) (hnn _) hr hu hj hj' hrank hX hY hd hdm hjd hj'd
      hhalf (fun j₁ _ _ => hcap _ (by omega) j₁) (fun j₂ _ _ => hcap _ h2M j₂) hdo hord
  · exact Certificates.BandsCoupled.word_tail ha (hgrid _ (by omega)) (hgrid _ h2M) (hnn _) (hnn _)
      hr hu hj hj' hrank hX hY hdo htail

/-- The two disjoint pairs can be counted separately and added to the five unpaired row caps. -/
theorem band5_twoPairs_le {c : Band5TerminalCell} {fixed : Bool} {a : ℝ} {mass : ℕ → ℝ}
    (hc : c.check = true) (hok : band5TwoPairsOK c fixed = true)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi) (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5 residualLarge5 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) (hmix : ScalarMixedRows 5 420 38 a mass) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ bandBaseline 5 := by
  simp only [band5TwoPairsOK, Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨⟨hrows, hw₁⟩, hw₂⟩, hcap⟩ := hok
  have hf := band5Terminal_floor hc ha hlo hhi
  have hpair₁ := band5_pair_le hw₁ hf ha hlo hnn hm hmix
  have hpair₂ := band5_pair_le hw₂ hf ha hlo hnn hm hmix
  have hpairs : mass 2 + mass 3 + (mass 1 + mass 4) ≤
      real c.hi * (real (gq band5PairFirst.bound) + real (gq band5PairSecond.bound)) := by
    have hp : 0 ≤ real (gq band5PairFirst.bound) + real (gq band5PairSecond.bound) :=
      add_nonneg (real_nonneg _) (real_nonneg _)
    have h := (add_le_add hpair₁ hpair₂).trans_eq (mul_add _ _ _).symm
    exact h.trans (mul_le_mul_of_nonneg_right hhi hp)
  have hrow (i : ℕ) (hi : i < 9) : mass i ≤ real (band5FrozenRowCap c fixed i) :=
    band5_frozen_row_le hc ha hlo hhi hm (by omega)
  have hrest : mass 0 + mass 5 + mass 6 + mass 7 + mass 8 ≤ real (band5UnpairedSum c fixed) := by
    simp only [band5UnpairedSum, real_sumQ, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith only [hrow 0 (by decide), hrow 5 (by decide), hrow 6 (by decide),
      hrow 7 (by decide), hrow 8 (by decide)]
  have htotal := le_real hcap
  rw [real_add, real_mul, real_add, real_baseline] at htotal
  rw [hf, hrows]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith only [hrest, hpairs, htotal]

end Erdos361
