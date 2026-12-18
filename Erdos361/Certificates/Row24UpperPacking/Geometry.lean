module

public import Erdos361.Certificates.Row24UpperPacking.Endpoints

/-! # Affine geometry checks of the upper packing cells -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form least cutoff ramp)

def w26Raw : Form := ((cutoff.smul 4).sub (.const 1)).sub (least.smul 7)

def Cell.trimSign (c : Cell) : Form := if c.zeroTrim then (Form.const 0).sub trimRaw else trimRaw

def orderEightRows (t : Form) : List Form :=
  let base := ((ramp.sub cutoff).add t).sub ((t.sub least).smul (1 / 8))
  [base.sub ((t.sub (.const (1 / 4))).smul (1 / 4)),
    base.sub (((Form.const (1 / 4)).sub least).smul (1 / 4))]

def Cell.star (c : Cell) : Form :=
  (((ramp.smul 16).sub (least.smul 15)).sub (c.trim.smul 12)).smul (1 / 13)

def Cell.parityRows (c : Cell) : List Form :=
  [floor.sub ((((Form.const 1).sub (least.smul 9)).sub (gap.smul 7)).smul (1 / 18)),
    floor.sub (span.smul (5 / 27)),
    floor.sub (span.smul (2 / 15)),
    cutoff.sub ((((Form.const 1).add (least.smul 4)).sub (c.star.smul 16)).smul (1 / 3)),
    (((least.smul 4).add (c.star.smul 8)).add (gap.smul 2)).sub (.const (4 / 9))]

def unitWidthRow : Form :=
  floor.sub ((((Form.const 1).sub (least.smul 9)).sub (floor.smul 2)).smul (10 / 189))

def Cell.geometryRows (c : Cell) : List Form :=
  [cutoff.sub (.const (61 / 140)), least.sub (.const (99 / 1000)),
    (Form.const (27 / 250)).sub least, beta.sub least, c.trimSign,
    ((Form.const 1).add (least.smul 12)).sub (cutoff.smul 5),
    floor.sub (span.smul (1 / c.divisor)),
    floor.sub ((span.add (w26Raw.smul (1 / 2))).smul (1 / c.divisor))] ++
    orderEightRows (cutoff.sub c.trim) ++ orderEightRows (cutoff.sub (c.trim.smul (1 / 2))) ++
    (if c.parity then c.parityRows else []) ++ (if c.unitSurplus then [] else [unitWidthRow])

def Cell.checkGeometry (c : Cell) : Bool :=
  c.shapeOK && c.geometryRows.all c.cornersOK

end Erdos361.Certificates.Row24UpperPacking
