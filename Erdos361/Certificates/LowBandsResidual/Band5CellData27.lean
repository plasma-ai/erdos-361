module

public import Erdos361.Certificates.LowBandsResidual.Band5Cells27
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Diverging00
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Diverging01
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Diverging02
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Diverging03
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed00
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed01
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed02
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed03
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed04
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed05
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed06
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed07
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed08
public import Erdos361.Certificates.LowBandsResidual.Band5Data27.Fixed09

/-! # Checked band-five intervals through order 27 -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open BandsScalar (real)

def band5DivergingCells27 : List Band5Cell27 :=
  band5DivergingCells27_0 ++
    band5DivergingCells27_1 ++
    band5DivergingCells27_2 ++
    band5DivergingCells27_3 ++
    band5DivergingCells27_4 ++
    band5DivergingCells27_5 ++
    band5DivergingCells27_6 ++
    band5DivergingCells27_7 ++
    band5DivergingCells27_8 ++
    band5DivergingCells27_9 ++
    band5DivergingCells27_10 ++
    band5DivergingCells27_11 ++
    band5DivergingCells27_12 ++
    band5DivergingCells27_13 ++
    band5DivergingCells27_14 ++
    band5DivergingCells27_15 ++
    band5DivergingCells27_16 ++
    band5DivergingCells27_17 ++
    band5DivergingCells27_18 ++
    band5DivergingCells27_19

theorem band5DivergingCells27_checked :
    band5DivergingCells27.all (Band5Cell27.check false) = true := by
  simp only [band5DivergingCells27, List.all_append, Bool.true_and,
    band5DivergingCells27_0_checked,
    band5DivergingCells27_1_checked,
    band5DivergingCells27_2_checked,
    band5DivergingCells27_3_checked,
    band5DivergingCells27_4_checked,
    band5DivergingCells27_5_checked,
    band5DivergingCells27_6_checked,
    band5DivergingCells27_7_checked,
    band5DivergingCells27_8_checked,
    band5DivergingCells27_9_checked,
    band5DivergingCells27_10_checked,
    band5DivergingCells27_11_checked,
    band5DivergingCells27_12_checked,
    band5DivergingCells27_13_checked,
    band5DivergingCells27_14_checked,
    band5DivergingCells27_15_checked,
    band5DivergingCells27_16_checked,
    band5DivergingCells27_17_checked,
    band5DivergingCells27_18_checked,
    band5DivergingCells27_19_checked]

def band5FixedCells27 : List Band5Cell27 :=
  band5FixedCells27_0 ++
    band5FixedCells27_1 ++
    band5FixedCells27_2 ++
    band5FixedCells27_3 ++
    band5FixedCells27_4 ++
    band5FixedCells27_5 ++
    band5FixedCells27_6 ++
    band5FixedCells27_7 ++
    band5FixedCells27_8 ++
    band5FixedCells27_9 ++
    band5FixedCells27_10 ++
    band5FixedCells27_11 ++
    band5FixedCells27_12 ++
    band5FixedCells27_13 ++
    band5FixedCells27_14 ++
    band5FixedCells27_15 ++
    band5FixedCells27_16 ++
    band5FixedCells27_17 ++
    band5FixedCells27_18 ++
    band5FixedCells27_19 ++
    band5FixedCells27_20 ++
    band5FixedCells27_21 ++
    band5FixedCells27_22 ++
    band5FixedCells27_23 ++
    band5FixedCells27_24 ++
    band5FixedCells27_25 ++
    band5FixedCells27_26 ++
    band5FixedCells27_27 ++
    band5FixedCells27_28 ++
    band5FixedCells27_29 ++
    band5FixedCells27_30 ++
    band5FixedCells27_31 ++
    band5FixedCells27_32 ++
    band5FixedCells27_33 ++
    band5FixedCells27_34 ++
    band5FixedCells27_35 ++
    band5FixedCells27_36 ++
    band5FixedCells27_37 ++
    band5FixedCells27_38 ++
    band5FixedCells27_39 ++
    band5FixedCells27_40 ++
    band5FixedCells27_41 ++
    band5FixedCells27_42 ++
    band5FixedCells27_43 ++
    band5FixedCells27_44 ++
    band5FixedCells27_45 ++
    band5FixedCells27_46 ++
    band5FixedCells27_47 ++
    band5FixedCells27_48 ++
    band5FixedCells27_49 ++
    band5FixedCells27_50 ++
    band5FixedCells27_51 ++
    band5FixedCells27_52 ++
    band5FixedCells27_53 ++
    band5FixedCells27_54 ++
    band5FixedCells27_55 ++
    band5FixedCells27_56 ++
    band5FixedCells27_57 ++
    band5FixedCells27_58 ++
    band5FixedCells27_59

theorem band5FixedCells27_checked :
    band5FixedCells27.all (Band5Cell27.check true) = true := by
  simp only [band5FixedCells27, List.all_append, Bool.true_and,
    band5FixedCells27_0_checked,
    band5FixedCells27_1_checked,
    band5FixedCells27_2_checked,
    band5FixedCells27_3_checked,
    band5FixedCells27_4_checked,
    band5FixedCells27_5_checked,
    band5FixedCells27_6_checked,
    band5FixedCells27_7_checked,
    band5FixedCells27_8_checked,
    band5FixedCells27_9_checked,
    band5FixedCells27_10_checked,
    band5FixedCells27_11_checked,
    band5FixedCells27_12_checked,
    band5FixedCells27_13_checked,
    band5FixedCells27_14_checked,
    band5FixedCells27_15_checked,
    band5FixedCells27_16_checked,
    band5FixedCells27_17_checked,
    band5FixedCells27_18_checked,
    band5FixedCells27_19_checked,
    band5FixedCells27_20_checked,
    band5FixedCells27_21_checked,
    band5FixedCells27_22_checked,
    band5FixedCells27_23_checked,
    band5FixedCells27_24_checked,
    band5FixedCells27_25_checked,
    band5FixedCells27_26_checked,
    band5FixedCells27_27_checked,
    band5FixedCells27_28_checked,
    band5FixedCells27_29_checked,
    band5FixedCells27_30_checked,
    band5FixedCells27_31_checked,
    band5FixedCells27_32_checked,
    band5FixedCells27_33_checked,
    band5FixedCells27_34_checked,
    band5FixedCells27_35_checked,
    band5FixedCells27_36_checked,
    band5FixedCells27_37_checked,
    band5FixedCells27_38_checked,
    band5FixedCells27_39_checked,
    band5FixedCells27_40_checked,
    band5FixedCells27_41_checked,
    band5FixedCells27_42_checked,
    band5FixedCells27_43_checked,
    band5FixedCells27_44_checked,
    band5FixedCells27_45_checked,
    band5FixedCells27_46_checked,
    band5FixedCells27_47_checked,
    band5FixedCells27_48_checked,
    band5FixedCells27_49_checked,
    band5FixedCells27_50_checked,
    band5FixedCells27_51_checked,
    band5FixedCells27_52_checked,
    band5FixedCells27_53_checked,
    band5FixedCells27_54_checked,
    band5FixedCells27_55_checked,
    band5FixedCells27_56_checked,
    band5FixedCells27_57_checked,
    band5FixedCells27_58_checked,
    band5FixedCells27_59_checked]

def band5Cells27 (fixed : Bool) : List Band5Cell27 :=
  cond fixed band5FixedCells27 band5DivergingCells27

def band5CellStart27 : NQ := NQ.ofFrac 1 672

theorem band5Cells27_checked (fixed : Bool) : (band5Cells27 fixed).all (Band5Cell27.check fixed) = true := by
  cases fixed
  · exact band5DivergingCells27_checked
  · exact band5FixedCells27_checked

set_option maxRecDepth 12000 in
theorem band5Cells27_chain (fixed : Bool) :
    band5CellChain27 (NQ.ofFrac 2 21) band5CellStart27 (band5Cells27 fixed) = true := by
  cases fixed <;> decide +kernel

theorem band5Cell27_cover (fixed : Bool) {a : ℝ}
    (ha : 1 / 672 < a) (ha' : a ≤ 2 / 21) :
    ∃ c ∈ band5Cells27 fixed, real c.cell.lo < a ∧ a ≤ real c.cell.hi ∧ c.check fixed = true := by
  have h0 : real band5CellStart27 < a := by
    simpa [band5CellStart27, real, NQ.val_ofFrac] using ha
  have h1 : a ≤ real (NQ.ofFrac 2 21) := by simpa [real, NQ.val_ofFrac] using ha'
  obtain ⟨c, hc, hlo, hhi⟩ := band5CellChain27_cover h1 h0 (band5Cells27_chain fixed)
  exact ⟨c, hc, hlo, hhi, List.all_eq_true.mp (band5Cells27_checked fixed) c hc⟩

end Erdos361.Certificates.LowBandsResidual
