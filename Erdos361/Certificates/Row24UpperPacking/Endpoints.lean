module

public import Erdos361.Certificates.Row24UpperPacking.CornerCaps
public import Erdos361.Certificates.Row24UpperPacking.Reduced

/-! # Exact endpoint checks and sparse fallback proofs for the upper packing cells -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form mass)

def massEndpoint (g : Form) : Form := mass.sub (g.smul (1 / g.cp))

def Program.endpointsOK (p : Program) (c : Cell) : Bool :=
  p.constraints.any fun row =>
    (decide (0 < row.cp ∧ 0 ≤ p.goal.cp) && c.cornersOK (atMass p.goal (massEndpoint row))) ||
    (decide (row.cp < 0) &&
      ((decide (p.goal.cp ≤ 0) && c.cornersOK (atMass p.goal (massEndpoint row))) ||
        c.cornersOK (floor.sub (massEndpoint row))))

def Cell.fallbackPrograms (c : Cell) : List Program :=
  c.reducedPrograms.filter fun p => !(p.endpointsOK c)

def Cell.checkReduced (c : Cell) (ws : List Proof) : Bool :=
  c.shapeOK && checkPrograms c.fallbackPrograms ws

end Erdos361.Certificates.Row24UpperPacking
