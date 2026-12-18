module

public import Erdos361.AffinePatterns
public import Erdos361.ComputableGridMasks
public import Erdos361.GridScoreBounds

/-!
# Computable periods and cutoffs

The graph and mask estimates determine a grid and an accuracy for the Fourier
scores. The number and size of the resulting test rows give a common period
and stabilization cutoff.
-/

@[expose] public section

namespace Erdos361

/-- Allocate one twelfth of the input tolerance to the mask loss. -/
def tableGridInput (x : ComputedTableInput) : ComputedTableInput :=
  (x.1, (x.2.1, 12 * (x.2.2 + 1) - 1))

/-- Reciprocal tolerance for a grid score. -/
def tableScorePrecision (x : ComputedTableInput) : ℕ :=
  24 * (x.2.2 + 1) * (computableGridGammaDen (tableGridInput x) + 1)

/-- Uniform bound on the absolute value of every affine test coefficient. -/
def tableRowBound (x : ComputedTableInput) : ℕ :=
  let p := tableGridInput x
  gridScoreRowBound (computableGridD p) (computableGridH p) (computableGridDim p)
    (computableGridK p) (tableScorePrecision x)

/-- An auxiliary cutoff for the large-parameter case and endpoint rounding. -/
def tablePadding (x : ComputedTableInput) : ℕ := 9 * (x.2.2 + 1) + 1

/-- Choose the period and cutoff from natural-number formulas. -/
def computedTableBounds (x : ComputedTableInput) : ℕ × ℕ :=
  if x.1.2 + 1 ≤ x.1.1 then
    (1, tablePadding x)
  else
    let p := tableGridInput x
    let d := computableGridDim p
    let L := tableRowBound x
    let rows := (2 * L + 1) ^ (d + 1)
    (affinePatternPeriod d L,
      max (tablePadding x) (max (computableGridCutoff p) (affinePatternCutoff rows d L)))

private theorem primrec_tableGridInput : Primrec tableGridInput :=
  Primrec.fst.pair
    ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.const 12)
          (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1)))

private theorem primrec_tableScorePrecision : Primrec tableScorePrecision :=
  Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 24) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp (primrec_computableGridGammaDen.comp primrec_tableGridInput))

private theorem primrec_tableRowBound : Primrec tableRowBound := by
  let hD := primrec_computableGridD.comp primrec_tableGridInput
  let hH := primrec_computableGridH.comp primrec_tableGridInput
  let hd := primrec_computableGridDim.comp primrec_tableGridInput
  let hK := primrec_computableGridK.comp primrec_tableGridInput
  let hmul := Primrec.nat_mul
  have hscale : Primrec (fun x : ComputedTableInput =>
      gridScoreScale (computableGridD (tableGridInput x)) (computableGridH (tableGridInput x))
        (computableGridDim (tableGridInput x)) (computableGridK (tableGridInput x))
        (tableScorePrecision x)) := by
    unfold gridScoreScale
    exact hmul.comp (hmul.comp (hmul.comp
      (hmul.comp (Primrec.const 2)
        (Primrec.succ.comp (hmul.comp (Primrec.const 3) (Primrec.nat_max.comp hD hH))))
      (Primrec.succ.comp (hmul.comp (hmul.comp (hmul.comp (Primrec.const 2) hD)
        (primrec_nat_pow.comp (hmul.comp (Primrec.const 2) hH) hd))
        (Primrec.succ.comp hd)))) (Primrec.succ.comp hK)) primrec_tableScorePrecision
  exact hmul.comp (Primrec.const 2)
    (hmul.comp (Primrec.const 16)
      (primrec_nat_pow.comp (Primrec.succ.comp hscale) (Primrec.const 5)))

private theorem primrec_affineMinorBound : Primrec₂ affineMinorBound :=
  (Primrec.nat_mul.comp (primrec_nat_factorial.comp Primrec.fst)
    (primrec_nat_pow.comp (Primrec.nat_max.comp (Primrec.const 1) Primrec.snd) Primrec.fst)).to₂

private theorem primrec_affinePatternPeriod : Primrec₂ affinePatternPeriod :=
  (primrec_nat_factorial.comp
    (primrec_affineMinorBound.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)).to₂

private theorem primrec_affinePatternCutoff :
    Primrec (fun p : ℕ × ℕ × ℕ => affinePatternCutoff p.1 p.2.1 p.2.2) := by
  unfold affinePatternCutoff
  exact Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_max.comp (Primrec.const 2)
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.fst))
      (primrec_affineMinorBound.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))

private theorem primrec_tablePadding : Primrec tablePadding :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 9)
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))

/-- The period and cutoff are primitive recursive in the input code. -/
theorem primrec_computedTableBounds : Primrec computedTableBounds := by
  have hd := primrec_computableGridDim.comp primrec_tableGridInput
  have hL := primrec_tableRowBound
  have hrows := primrec_nat_pow.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hL)) (Primrec.succ.comp hd)
  unfold computedTableBounds
  exact Primrec.ite
    (Primrec.nat_le.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.fst))
    ((Primrec.const 1).pair primrec_tablePadding)
    ((primrec_affinePatternPeriod.comp hd hL).pair
      (Primrec.nat_max.comp primrec_tablePadding
        (Primrec.nat_max.comp (primrec_computableGridCutoff.comp primrec_tableGridInput)
          (primrec_affinePatternCutoff.comp (hrows.pair (hd.pair hL))))))

end Erdos361
