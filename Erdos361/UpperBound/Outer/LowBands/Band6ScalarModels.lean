module

public import Erdos361.Certificates.LowBandsDense.Sound
public import Erdos361.Certificates.LowBandsResidual.Band6Slots
public import Erdos361.UpperBound.Outer.LowBands.TerminalMixedRows
import Erdos361.Certificates.BandsCoupled.RowSound
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.LowBands.Band6TopRank
import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Scalar row models for band six

The pure and mixed rows use the same corrected masses at the join. A top order below the
correction cutoff supplies the density and strip caps of the fixed branch. An order at least
the cutoff gives the reciprocal density with the existing correction and the physical strip
width. -/

@[expose] public section

namespace Erdos361

open Certificates (NQ)
open Certificates.BandsScalar (real)
open Certificates.BandsCoupled (real_nonneg)
open Certificates.LowBandsDense (Support WordSum)
open Certificates.LowBandsResidual

/-- A residual sixfold top quotient and sparse phases give both row models at the join. -/
theorem band6_scalarModels {S : AddSubmonoid ℕ} {n x d D : ℕ} (fixed : Bool)
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S)
    (hD : 1 ≤ D) (hdiv : 420 ∣ n) (hsparse : SparsePhases S n x ⌊bandJoin 6 * n⌋₊ 32)
    (hd : 44 ≤ d) (hdx : d ∣ x) (htop : Support d 6 (rowResidues S d ⌊bandJoin 6 * n⌋₊))
    (hword : ¬ WordSum (rowResidues S d ⌊bandJoin 6 * n⌋₊) 6 (n : ZMod d))
    (hcase : if fixed then d < D else D ≤ d) :
    let E := ⌊bandJoin 6 * n⌋₊
    ScalarRowModel 6 ((x : ℝ) / n) residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) (correctedBandRowMass S 6 n x E D) ∧
    ScalarTerminalMixedRows 6 420 32 D ((x : ℝ) / n) (correctedBandRowMass S 6 n x E D) := by
  intro E
  have hE : E ≤ ⌊bandJoin 6 * n⌋₊ := le_rfl
  have hmiss' (q : ℕ) (hq : ¬ q ∣ n) : ¬ q ∣ 420 := fun h => hq (h.trans hdiv)
  have hev : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv)
  have hsmall (h q j : ℕ) (hh : 6 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq32 : q < 32)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualSmall6 h :=
    (residual6_ranks hh hq (hmiss' q hqn) hj hr).1 hq32
  have hlarge (h q j : ℕ) (hh : 6 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq32 : 32 ≤ q)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualLarge6 h :=
    (residual6_ranks hh hq (hmiss' q hqn) hj hr).2 hq32
  have hsupply (Y h : ℕ) (hh : 6 ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hcaps :
      (∀ i, bandRowMass S n x E i ≤ ((x : ℝ) / n) * real (band6TopCap fixed) + ((x : ℝ) / n) / D) ∧
      (let a := (x : ℝ) / n
       let M := ⌊bandJoin 6 / a⌋₊
       bandRowMass S n x E (M - 1) ≤
        (bandJoin 6 - M * a) * real (band6StripCap fixed) + (D : ℝ) / n) := by
    cases fixed
    · have hdD : D ≤ d := by simpa using hcase
      have hj : 1 ≤ (projectedBandRow S x E d).card := Finset.card_pos.mpr
        ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x E)⟩
      have htop' : 6 * ((projectedBandRow S x E d).card - 1) + 2 ≤ d := by
        simpa only [projectedBandRow_eq_image, image_cast_rowResidues hdx] using htop.card
      obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (k := 6)
        (by norm_num) hn hx hxS hmin hD hdx hdD le_rfl hE hj htop'
      rw [show real (band6TopCap false) = 1 / 6 by norm_num [band6TopCap, real, NQ.val_ofFrac],
        show real (band6StripCap false) = 1 by norm_num [band6StripCap, real, NQ.val_ofNat]]
      exact ⟨by simpa only [Nat.cast_ofNat] using hcap, hstrip⟩
    · have hdD : d < D := by simpa using hcase
      have hfixed := band6_projectedTopRank_le (x := x) hd hdiv hdx htop hword
      obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := 6)
        hn hx hxS hmin (by omega) hdx hdD.le le_rfl hE hfixed
      rw [show real (band6TopCap true) = 8 / 45 by norm_num [band6TopCap, real, NQ.val_ofFrac],
        show real (band6StripCap true) = 8 / 45 by norm_num [band6StripCap, real, NQ.val_ofFrac]]
      exact ⟨fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity)), hstrip⟩
  exact ⟨scalarRowModel_of_physicalRanks evenSaving (by norm_num) hn hx hxS hmin hD hE le_rfl
      hsparse hsupply (fun h => (residual6_caps_nonneg h).1) (fun h => (residual6_caps_nonneg h).2)
      hsmall hlarge (real_nonneg _) (real_nonneg _) hcaps.1 hcaps.2,
    scalarTerminalMixedRows_of_physical hn hx hxS hmin hmiss hev hdiv hD hE le_rfl hsparse⟩

end Erdos361
