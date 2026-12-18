module

public import Erdos361.Exact.FifthProfileResidualChecks
import Erdos361.Certificates.LowBandsResidual.Band5CellData27

/-! # Strict checks for the residual intervals through order 27

Ten two-row comparisons attain the weak budget with the recorded
weight on the final choice. A second weight for each top alternative
closes these comparisons on the same intervals. Both checks run on
each replacement cell, including the original word and row checks.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual Certificates.BandsScalar

private def reweight (fixed : Bool) (c : Band5Cell27) : Band5Cell27 :=
  let proof := match c.proof with
    | .pair coeff small large tail [p, q, r] words =>
      let w := if fixed then NQ.ofFrac 59 100 else NQ.ofFrac 12 100
      Band5CellProof27.pair coeff small large tail [p, q, { r with weight := w }] words
    | proof => proof
  ⟨c.cell, proof⟩

private def fifthChecked (fixed : Bool) (c : Band5Cell27) : Bool :=
  let d := reweight fixed c
  fifthCheck fixed c || (d.check fixed && fifthCheck fixed d)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem diverging0 :
    band5DivergingCells27_0.all (fifthChecked false) = true := by decide +kernel

private theorem diverging1 :
    band5DivergingCells27_1.all (fifthChecked false) = true := by decide +kernel

private theorem diverging2 :
    band5DivergingCells27_2.all (fifthChecked false) = true := by decide +kernel

private theorem diverging3 :
    band5DivergingCells27_3.all (fifthChecked false) = true := by decide +kernel

private theorem diverging4 :
    band5DivergingCells27_4.all (fifthChecked false) = true := by decide +kernel

private theorem diverging5 :
    band5DivergingCells27_5.all (fifthChecked false) = true := by decide +kernel

private theorem diverging6 :
    band5DivergingCells27_6.all (fifthChecked false) = true := by decide +kernel

private theorem diverging7 :
    band5DivergingCells27_7.all (fifthChecked false) = true := by decide +kernel

private theorem diverging8 :
    band5DivergingCells27_8.all (fifthChecked false) = true := by decide +kernel

private theorem diverging9 :
    band5DivergingCells27_9.all (fifthChecked false) = true := by decide +kernel

private theorem diverging10 :
    band5DivergingCells27_10.all (fifthChecked false) = true := by decide +kernel

private theorem diverging11 :
    band5DivergingCells27_11.all (fifthChecked false) = true := by decide +kernel

private theorem diverging12 :
    band5DivergingCells27_12.all (fifthChecked false) = true := by decide +kernel

private theorem diverging13 :
    band5DivergingCells27_13.all (fifthChecked false) = true := by decide +kernel

private theorem diverging14 :
    band5DivergingCells27_14.all (fifthChecked false) = true := by decide +kernel

private theorem diverging15 :
    band5DivergingCells27_15.all (fifthChecked false) = true := by decide +kernel

private theorem diverging16 :
    band5DivergingCells27_16.all (fifthChecked false) = true := by decide +kernel

private theorem diverging17 :
    band5DivergingCells27_17.all (fifthChecked false) = true := by decide +kernel

private theorem diverging18 :
    band5DivergingCells27_18.all (fifthChecked false) = true := by decide +kernel

private theorem diverging19 :
    band5DivergingCells27_19.all (fifthChecked false) = true := by decide +kernel

private theorem diverging_ok :
    band5DivergingCells27.all (fifthChecked false) = true := by
  simp only [band5DivergingCells27, List.all_append,
    diverging0, diverging1, diverging2, diverging3, diverging4, diverging5,
    diverging6, diverging7, diverging8, diverging9, diverging10, diverging11,
    diverging12, diverging13, diverging14, diverging15, diverging16, diverging17,
    diverging18, diverging19,
    Bool.and_self]

private theorem fixed0 :
    band5FixedCells27_0.all (fifthChecked true) = true := by decide +kernel

private theorem fixed1 :
    band5FixedCells27_1.all (fifthChecked true) = true := by decide +kernel

private theorem fixed2 :
    band5FixedCells27_2.all (fifthChecked true) = true := by decide +kernel

private theorem fixed3 :
    band5FixedCells27_3.all (fifthChecked true) = true := by decide +kernel

private theorem fixed4 :
    band5FixedCells27_4.all (fifthChecked true) = true := by decide +kernel

private theorem fixed5 :
    band5FixedCells27_5.all (fifthChecked true) = true := by decide +kernel

private theorem fixed6 :
    band5FixedCells27_6.all (fifthChecked true) = true := by decide +kernel

private theorem fixed7 :
    band5FixedCells27_7.all (fifthChecked true) = true := by decide +kernel

private theorem fixed8 :
    band5FixedCells27_8.all (fifthChecked true) = true := by decide +kernel

private theorem fixed9 :
    band5FixedCells27_9.all (fifthChecked true) = true := by decide +kernel

private theorem fixed10 :
    band5FixedCells27_10.all (fifthChecked true) = true := by decide +kernel

private theorem fixed11 :
    band5FixedCells27_11.all (fifthChecked true) = true := by decide +kernel

private theorem fixed12 :
    band5FixedCells27_12.all (fifthChecked true) = true := by decide +kernel

private theorem fixed13 :
    band5FixedCells27_13.all (fifthChecked true) = true := by decide +kernel

private theorem fixed14 :
    band5FixedCells27_14.all (fifthChecked true) = true := by decide +kernel

private theorem fixed15 :
    band5FixedCells27_15.all (fifthChecked true) = true := by decide +kernel

private theorem fixed16 :
    band5FixedCells27_16.all (fifthChecked true) = true := by decide +kernel

private theorem fixed17 :
    band5FixedCells27_17.all (fifthChecked true) = true := by decide +kernel

private theorem fixed18 :
    band5FixedCells27_18.all (fifthChecked true) = true := by decide +kernel

private theorem fixed19 :
    band5FixedCells27_19.all (fifthChecked true) = true := by decide +kernel

private theorem fixed20 :
    band5FixedCells27_20.all (fifthChecked true) = true := by decide +kernel

private theorem fixed21 :
    band5FixedCells27_21.all (fifthChecked true) = true := by decide +kernel

private theorem fixed22 :
    band5FixedCells27_22.all (fifthChecked true) = true := by decide +kernel

private theorem fixed23 :
    band5FixedCells27_23.all (fifthChecked true) = true := by decide +kernel

private theorem fixed24 :
    band5FixedCells27_24.all (fifthChecked true) = true := by decide +kernel

private theorem fixed25 :
    band5FixedCells27_25.all (fifthChecked true) = true := by decide +kernel

private theorem fixed26 :
    band5FixedCells27_26.all (fifthChecked true) = true := by decide +kernel

private theorem fixed27 :
    band5FixedCells27_27.all (fifthChecked true) = true := by decide +kernel

private theorem fixed28 :
    band5FixedCells27_28.all (fifthChecked true) = true := by decide +kernel

private theorem fixed29 :
    band5FixedCells27_29.all (fifthChecked true) = true := by decide +kernel

private theorem fixed30 :
    band5FixedCells27_30.all (fifthChecked true) = true := by decide +kernel

private theorem fixed31 :
    band5FixedCells27_31.all (fifthChecked true) = true := by decide +kernel

private theorem fixed32 :
    band5FixedCells27_32.all (fifthChecked true) = true := by decide +kernel

private theorem fixed33 :
    band5FixedCells27_33.all (fifthChecked true) = true := by decide +kernel

private theorem fixed34 :
    band5FixedCells27_34.all (fifthChecked true) = true := by decide +kernel

private theorem fixed35 :
    band5FixedCells27_35.all (fifthChecked true) = true := by decide +kernel

private theorem fixed36 :
    band5FixedCells27_36.all (fifthChecked true) = true := by decide +kernel

private theorem fixed37 :
    band5FixedCells27_37.all (fifthChecked true) = true := by decide +kernel

private theorem fixed38 :
    band5FixedCells27_38.all (fifthChecked true) = true := by decide +kernel

private theorem fixed39 :
    band5FixedCells27_39.all (fifthChecked true) = true := by decide +kernel

private theorem fixed40 :
    band5FixedCells27_40.all (fifthChecked true) = true := by decide +kernel

private theorem fixed41 :
    band5FixedCells27_41.all (fifthChecked true) = true := by decide +kernel

private theorem fixed42 :
    band5FixedCells27_42.all (fifthChecked true) = true := by decide +kernel

private theorem fixed43 :
    band5FixedCells27_43.all (fifthChecked true) = true := by decide +kernel

private theorem fixed44 :
    band5FixedCells27_44.all (fifthChecked true) = true := by decide +kernel

private theorem fixed45 :
    band5FixedCells27_45.all (fifthChecked true) = true := by decide +kernel

private theorem fixed46 :
    band5FixedCells27_46.all (fifthChecked true) = true := by decide +kernel

private theorem fixed47 :
    band5FixedCells27_47.all (fifthChecked true) = true := by decide +kernel

private theorem fixed48 :
    band5FixedCells27_48.all (fifthChecked true) = true := by decide +kernel

private theorem fixed49 :
    band5FixedCells27_49.all (fifthChecked true) = true := by decide +kernel

private theorem fixed50 :
    band5FixedCells27_50.all (fifthChecked true) = true := by decide +kernel

private theorem fixed51 :
    band5FixedCells27_51.all (fifthChecked true) = true := by decide +kernel

private theorem fixed52 :
    band5FixedCells27_52.all (fifthChecked true) = true := by decide +kernel

private theorem fixed53 :
    band5FixedCells27_53.all (fifthChecked true) = true := by decide +kernel

private theorem fixed54 :
    band5FixedCells27_54.all (fifthChecked true) = true := by decide +kernel

private theorem fixed55 :
    band5FixedCells27_55.all (fifthChecked true) = true := by decide +kernel

private theorem fixed56 :
    band5FixedCells27_56.all (fifthChecked true) = true := by decide +kernel

private theorem fixed57 :
    band5FixedCells27_57.all (fifthChecked true) = true := by decide +kernel

private theorem fixed58 :
    band5FixedCells27_58.all (fifthChecked true) = true := by decide +kernel

private theorem fixed59 :
    band5FixedCells27_59.all (fifthChecked true) = true := by decide +kernel

private theorem fixed_ok :
    band5FixedCells27.all (fifthChecked true) = true := by
  simp only [band5FixedCells27, List.all_append,
    fixed0, fixed1, fixed2, fixed3, fixed4, fixed5,
    fixed6, fixed7, fixed8, fixed9, fixed10, fixed11,
    fixed12, fixed13, fixed14, fixed15, fixed16, fixed17,
    fixed18, fixed19, fixed20, fixed21, fixed22, fixed23,
    fixed24, fixed25, fixed26, fixed27, fixed28, fixed29,
    fixed30, fixed31, fixed32, fixed33, fixed34, fixed35,
    fixed36, fixed37, fixed38, fixed39, fixed40, fixed41,
    fixed42, fixed43, fixed44, fixed45, fixed46, fixed47,
    fixed48, fixed49, fixed50, fixed51, fixed52, fixed53,
    fixed54, fixed55, fixed56, fixed57, fixed58, fixed59,
    Bool.and_self]

private theorem fifth_checked (fixed : Bool) :
    (band5Cells27 fixed).all (fifthChecked fixed) = true := by
  cases fixed
  · exact diverging_ok
  · exact fixed_ok

/-- Every scale has a cell passing both the row checks and the strict comparisons. -/
theorem fifth_residual_cover (fixed : Bool) {a : ℝ} (hl : 1 / 672 < a) (hu : a ≤ 2 / 21) :
    ∃ c : Band5Cell27, real c.cell.lo < a ∧ a ≤ real c.cell.hi ∧
      c.check fixed = true ∧ fifthCheck fixed c = true := by
  obtain ⟨c, hc, hlo, hhi, hcheck⟩ := band5Cell27_cover fixed hl hu
  have h := List.all_eq_true.mp (fifth_checked fixed) c hc
  simp only [fifthChecked, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨c, hlo, hhi, hcheck, h⟩
  exact ⟨reweight fixed c, hlo, hhi, h⟩

end Erdos361.Reciprocal
