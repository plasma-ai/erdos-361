module

public import Erdos361.UpperBound.Outer.LowBands.Band5Trim
public import Erdos361.UpperBound.Outer.LowBands.Band5SmallScale
public import Erdos361.UpperBound.Outer.LowBands.Band5HighScale
import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Erdos361.UpperBound.Outer.LowBands.PrimeBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The band-five residual prefix and profile -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense (Support)
open Certificates.LowBandsResidual

/-- The two end ranges, together with any proof of the intermediate finite row bound,
give the residual prefix estimate. -/
theorem semigroupPrefixCard_le_band5_of_middleRows {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (fixed : Bool) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : 420 ∣ n)
    (hsparse : SparsePhases S n x ⌊bandJoin 5 * n⌋₊ 38) (hd : 52 ≤ d) (hdx : d ∣ x)
    (htop : Support d 5 (rowResidues S d ⌊bandJoin 5 * n⌋₊)) (hdn : ¬ d ∣ n)
    (hcase : if fixed then d < D else D ≤ d)
    (hmiddle : 1 / 672 < (x : ℝ) / n → (x : ℝ) / n ≤ 2 / 21 →
      ∑ i ∈ Finset.range ⌊bandJoin 5 / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass S 5 n x ⌊bandJoin 5 * n⌋₊ D i ≤ bandBaseline 5) :
    (semigroupPrefixCard S ⌊bandJoin 5 * n⌋₊ : ℝ) ≤
      n * bandBaseline 5 + n * (bandJoin 5 / D) + D + 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 5 = 1 / 42 := by norm_num [bandBaseline]
  rcases le_or_gt ((x : ℝ) / n) (5 / 42) with htrim | htrim
  · rcases le_or_gt ((x : ℝ) / n) (1 / 672) with htiny | htiny
    · have h := semigroupPrefixCard_le_band5SmallScale fixed hn hx hxS hmin hmiss hD hdiv hsparse
        hd hdx htop hdn hcase htiny
      linarith
    have hsum : ∑ i ∈ Finset.range ⌊bandJoin 5 / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass S 5 n x ⌊bandJoin 5 * n⌋₊ D i ≤ bandBaseline 5 := by
      rcases le_or_gt ((x : ℝ) / n) (2 / 21) with ha | ha
      · exact hmiddle htiny ha
      · have hrows := (band5_scalarModels fixed hn hx hxS hmin hmiss hD hdiv hsparse hd hdx
          htop hdn hcase).1
        exact band5_high_rows_le fixed ha htrim hrows
    have hbase' : bandBase 5 (bandJoin 5) = bandBaseline 5 := by
      norm_num [bandBase, bandJoin, bandBaseline]
    have h := semigroupPrefixCard_le_of_correctedSum (k := 5) (s := bandJoin 5) hn hx hxS hmin
      (by rwa [min_self])
    rw [hbase'] at h
    linarith
  · have h := semigroupPrefixCard_le_band5Trim hmiss (dvd_trans (by decide : 2 ∣ 420) hdiv)
      hmin ((lt_div_iff₀ hnR).mp htrim).le
    rw [hjoin, hbase]
    linarith [show 0 ≤ (n : ℝ) * ((4 / 21 : ℝ) / D) by positivity]

/-- The finite corrected prefix estimate for every sufficiently large cutoff implies the
residual profile bound, after taking the error to zero. -/
theorem band5_residual_le_of_eventually_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {D₀ : ℕ}
    (h : ∀ D : ℕ, 1 ≤ D → D₀ ≤ D → ∀ᶠ n : ℕ in U,
      (semigroupPrefixCard (S n) ⌊bandJoin 5 * n⌋₊ : ℝ) ≤
        n * bandBaseline 5 + n * (bandJoin 5 / D) + D + 2) :
    P (4 / 21) ≤ 1 / 42 := by
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 5 = 1 / 42 := by norm_num [bandBaseline]
  have hjoin₀ : 0 ≤ bandJoin 5 := by rw [hjoin]; norm_num
  rw [← hjoin, ← hbase]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨D, hD⟩ := exists_nat_gt (max (bandJoin 5 / ε) (D₀ : ℝ))
  have hDR : (0 : ℝ) < D := ((div_nonneg hjoin₀ hε.le).trans (le_max_left _ _)).trans_lt hD
  have hD1 : 1 ≤ D := by exact_mod_cast hDR
  have hD₀ : D₀ ≤ D := by exact_mod_cast ((le_max_right _ _).trans hD.le)
  have herr : bandJoin 5 / D < ε := by
    have he := (le_max_left _ _).trans_lt hD
    rw [div_lt_iff₀ hε] at he
    rw [div_lt_iff₀ hDR]
    linarith
  have hlim : P (bandJoin 5) ≤ bandBaseline 5 + bandJoin 5 / D :=
    profile_le_of_eventually_card_le (C := (D : ℝ) + 2) hP.toIsProfile
      ((h D hD1 hD₀).mono fun n hn => by rw [mul_add]; linarith)
  linarith

/-- Residual top witnesses and the intermediate corrected row bound give the join estimate. -/
theorem band5_residual_le_of_middleRows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊bandJoin 5 * n⌋₊))
    (hfib : ∀ d, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin 5 * n⌋₊ r).card ≤ leastPositive (S n) / d)
    (hmiddle : ∀ D : ℕ, 1 ≤ D → ∀ᶠ n : ℕ in U,
      1 / 672 < (leastPositive (S n) : ℝ) / n → (leastPositive (S n) : ℝ) / n ≤ 2 / 21 →
      ∑ i ∈ Finset.range ⌊bandJoin 5 / ((leastPositive (S n) : ℝ) / n)⌋₊,
        correctedBandRowMass (S n) 5 n (leastPositive (S n)) ⌊bandJoin 5 * n⌋₊ D i ≤
          bandBaseline 5) : P (4 / 21) ≤ 1 / 42 := by
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range 38, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin 5 * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun n h => absurd h (lt_irrefl 0)
    · exact (hfib d hd0 (Finset.mem_range.mp hd)).mono fun n h _ => h
  refine band5_residual_le_of_eventually_prefix hP (D₀ := 0) fun D hD _ => ?_
  filter_upwards [hP.omits, hP.le_atTop (eventually_gt_atTop 0), hn, hx, htop, hfibs, hmiddle D hD]
    with n hmiss hn0 hdiv hx0 ⟨d, hd, hdx, hdn, hsup⟩ hfibn hmid
  set x := leastPositive (S n)
  have hxS : x ∈ S n := leastPositive_mem hx0
  have hmin (y : ℕ) (hy : y ∈ S n) (hy0 : 0 < y) : x ≤ y := Nat.sInf_le ⟨hy0, hy⟩
  have hsparse := sparsePhases_of_fibers (n := n) (E := ⌊bandJoin 5 * n⌋₊) (J := 38) hx0 hxS
    fun q hq hq38 => hfibn q (Finset.mem_range.mpr hq38) hq
  by_cases hdD : d < D
  · exact semigroupPrefixCard_le_band5_of_middleRows true hn0 hx0 hxS hmin hmiss hD hdiv hsparse
      hd hdx hsup hdn hdD hmid
  · exact semigroupPrefixCard_le_band5_of_middleRows false hn0 hx0 hxS hmin hmiss hD hdiv hsparse
      hd hdx hsup hdn (le_of_not_gt hdD) hmid

/-- The two end ranges give the join estimate whenever the limiting ratio belongs to their interiors. -/
theorem band5_endRanges_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (htop : ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊bandJoin 5 * n⌋₊))
    (hfib : ∀ d, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin 5 * n⌋₊ r).card ≤ leastPositive (S n) / d)
    (ha : a < 1 / 672 ∨ 2 / 21 < a) : P (4 / 21) ≤ 1 / 42 := by
  refine band5_residual_le_of_middleRows hP hn hx htop hfib fun D hD => ?_
  rcases ha with ha | ha
  · filter_upwards [hP.scale.eventually (gt_mem_nhds ha)] with n hA hleft _
    exact False.elim (hleft.not_gt hA)
  · filter_upwards [hP.scale.eventually (lt_mem_nhds ha)] with n hA _ hright
    exact False.elim (hA.not_ge hright)

end Erdos361
