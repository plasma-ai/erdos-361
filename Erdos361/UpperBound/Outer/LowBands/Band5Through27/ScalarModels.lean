module

public import Erdos361.Certificates.LowBandsDense.Sound
public import Erdos361.Certificates.LowBandsResidual.Band5Profile27
public import Erdos361.UpperBound.Outer.LowBands.TerminalMixedRows
import Erdos361.Certificates.BandsCoupled.RowSound
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Band 5 row models with sparsity through order 27

The pure and mixed rows use the same corrected masses at the join. A top order below the
correction cutoff supplies the density and strip caps of the fixed branch. An order at least
the cutoff gives the reciprocal density with the existing correction and the physical strip
width. -/

@[expose] public section

namespace Erdos361

open Certificates (NQ)
open Certificates.BandsScalar (real)
open Certificates.BandsCoupled (real_nonneg)
open Certificates.LowBandsDense (Support)
open Certificates.LowBandsResidual

/-- A residual fivefold top quotient and sparse phases give both row models at the join. -/
theorem band5_scalarModels_through27 {S : AddSubmonoid ℕ} {n x d D : ℕ} (fixed : Bool)
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S)
    (hD : 1 ≤ D) (hdiv : 420 ∣ n) (hsparse : SparsePhases S n x ⌊bandJoin 5 * n⌋₊ 28)
    (hd : 52 ≤ d) (hdx : d ∣ x) (htop : Support d 5 (rowResidues S d ⌊bandJoin 5 * n⌋₊))
    (hdn : ¬ d ∣ n)
    (hcase : if fixed then d < D else D ≤ d) :
    let E := ⌊bandJoin 5 * n⌋₊
    ScalarRowModel 5 ((x : ℝ) / n) residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) (correctedBandRowMass S 5 n x E D) ∧
    ScalarTerminalMixedRows 5 420 28 D ((x : ℝ) / n) (correctedBandRowMass S 5 n x E D) := by
  intro E
  have hE : E ≤ ⌊bandJoin 5 * n⌋₊ := le_rfl
  have hmiss' (q : ℕ) (hq : ¬ q ∣ n) : ¬ q ∣ 420 := fun h => hq (h.trans hdiv)
  have hev : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv)
  have hsmall (h q j : ℕ) (hh : 5 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq28 : q < 28)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualSmall5Through27 h :=
    (residual5Through27_ranks hh hq (hmiss' q hqn) hj hr).1 hq28
  have hlarge (h q j : ℕ) (hh : 5 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq28 : 28 ≤ q)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualLarge5Through27 h :=
    (residual5Through27_ranks hh hq (hmiss' q hqn) hj hr).2 hq28
  have hsupply (Y h : ℕ) (hh : 5 ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hj : 1 ≤ (projectedBandRow S x E d).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x E)⟩
  have htop' : 5 * ((projectedBandRow S x E d).card - 1) + 2 ≤ d := by
    simpa only [projectedBandRow_eq_image, image_cast_rowResidues hdx] using htop.card
  have hcaps :
      (∀ i, bandRowMass S n x E i ≤ ((x : ℝ) / n) * real (band5TopCap fixed) + ((x : ℝ) / n) / D) ∧
      (let a := (x : ℝ) / n
       let M := ⌊bandJoin 5 / a⌋₊
       bandRowMass S n x E (M - 1) ≤
        (bandJoin 5 - M * a) * real (band5StripCap fixed) + (D : ℝ) / n) := by
    cases fixed
    · have hdD : D ≤ d := by simpa using hcase
      obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (k := 5)
        (by norm_num) hn hx hxS hmin hD hdx hdD le_rfl hE hj htop'
      rw [show real (band5TopCap false) = 1 / 5 by norm_num [band5TopCap, real, NQ.val_ofFrac],
        show real (band5StripCap false) = 1 by norm_num [band5StripCap, real, NQ.val_ofNat]]
      exact ⟨by simpa only [Nat.cast_ofNat] using hcap, hstrip⟩
    · have hdD : d < D := by simpa using hcase
      have hrank : 5 * ((projectedBandRow S x E d).card - 1) + 2 + evenSaving 5 d ≤ d := by
        simpa [evenSaving] using htop'
      have hfixed := largeCapOK_sound band5TopCap_checked (hmiss' d hdn) (by decide) hd hj hrank
      obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := 5)
        hn hx hxS hmin (by omega) hdx hdD.le le_rfl hE hfixed
      exact ⟨fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity)), hstrip⟩
  exact ⟨scalarRowModel_of_physicalRanks evenSaving (by norm_num) hn hx hxS hmin hD hE le_rfl
      hsparse hsupply (fun h => (residual5Through27_caps_nonneg h).1) (fun h => (residual5Through27_caps_nonneg h).2)
      hsmall hlarge (real_nonneg _) (real_nonneg _) hcaps.1 hcaps.2,
    scalarTerminalMixedRows_of_physical hn hx hxS hmin hmiss hev hdiv hD hE le_rfl hsparse⟩

end Erdos361
