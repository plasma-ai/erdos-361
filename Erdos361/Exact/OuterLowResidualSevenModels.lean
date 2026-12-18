module

public import Erdos361.UpperBound.Outer.LowBands.Band9Residual
public import Erdos361.UpperBound.Outer.LowBands.MixedRows
public import Erdos361.Certificates.LowBandsResidual.Main7
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Corrected rows for band seven at the join

The rank bound at the join supplies both caps for a fixed top quotient.
Mixed rows only need the sparse phases below 30. -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LowBandsResidual

/-- A residual sevenfold top quotient and sparse phases give both row models at the join. -/
theorem outer_low_seven_models {S : AddSubmonoid ℕ} {n x d D : ℕ} (fixed : Bool)
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S)
    (hD : 1 ≤ D) (hdiv : 840 ∣ n) (hsparse : SparsePhases S n x ⌊bandJoin 7 * n⌋₊ 32)
    (hd : 44 ≤ d) (hdx : d ∣ x)
    (htop : 7 * ((rowResidues S d ⌊bandJoin 7 * n⌋₊).card - 1) + 2 ≤ d)
    (hdn : ¬ d ∣ n) (hcase : if fixed then d < D else D ≤ d) :
    let E := ⌊bandJoin 7 * n⌋₊
    ScalarRowModel 7 ((x : ℝ) / n) residualSmall7 residualLarge7 (if fixed then 7 / 44 else 1 / 7)
      (if fixed then 7 / 44 else 1) (correctedBandRowMass S 7 n x E D) ∧
    ScalarMixedRows 7 840 30 ((x : ℝ) / n) (correctedBandRowMass S 7 n x E D) := by
  intro E
  have hmiss' (q : ℕ) (hq : ¬ q ∣ n) : ¬ q ∣ 840 := fun h => hq (h.trans hdiv)
  have hev : Even n := (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv))
  have hcaps := residual7_caps_nonneg
  have hsmall (h q j : ℕ) (hh : 7 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq32 : q < 32)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualSmall7 h :=
    (residual7_ranks hh hq (hmiss' q hqn) hj hr).1 hq32
  have hlarge (h q j : ℕ) (hh : 7 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq32 : 32 ≤ q)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualLarge7 h :=
    (residual7_ranks hh hq (hmiss' q hqn) hj hr).2 hq32
  have hsupply (Y h : ℕ) (hh : 7 ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hP (h : ℕ) : 0 ≤ residualSmall7 h := (hcaps h).1
  have hL (h : ℕ) : 0 ≤ residualLarge7 h ∧ 1 / (h : ℝ) ≤ residualLarge7 h := (hcaps h).2
  have hE : E ≤ ⌊bandJoin 7 * n⌋₊ := le_rfl
  have hj : 1 ≤ (projectedBandRow S x E d).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x E)⟩
  have htop' : 7 * ((projectedBandRow S x E d).card - 1) + 2 ≤ d := by
    simpa only [projectedBandRow, image_cast_rowResidues hdx] using htop
  have hsparse30 : SparsePhases S n x E 30 := fun H hnH hJ g => hsparse H hnH (by omega) g
  refine ⟨?_, scalarMixedRows_of_physical hn hx hxS hmiss hdiv hE le_rfl hsparse30⟩
  cases fixed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hdD : D ≤ d := by simpa using hcase
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (k := 7) (by norm_num) hn hx hxS hmin hD hdx
      hdD le_rfl hE hj htop'
    exact scalarRowModel_of_physicalRanks evenSaving (by norm_num) hn hx hxS hmin hD hE le_rfl
      hsparse hsupply hP hL hsmall hlarge (by norm_num) (by norm_num)
      (by simpa only [Nat.cast_ofNat] using hcap) hstrip
  · have hdD : d < D := by simpa using hcase
    have hfixed : ((projectedBandRow S x E d).card : ℝ) / d ≤ 7 / 44 :=
      residual7_top hd (hmiss' d hdn) hj htop'
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := 7) hn hx hxS hmin (by omega) hdx
      hdD.le le_rfl hE hfixed
    exact scalarRowModel_of_physicalRanks evenSaving (by norm_num) hn hx hxS hmin hD hE le_rfl
      hsparse hsupply hP hL hsmall hlarge (by norm_num) (by norm_num)
      (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity))) hstrip

end Erdos361.Reciprocal
