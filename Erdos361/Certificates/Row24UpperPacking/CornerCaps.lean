module

public import Erdos361.Certificates.Row24UpperPacking.Checker

/-! # Named donor caps for the corner packing cells -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form least cutoff mass)

def atMass (f cap : Form) : Form :=
  (f.sub (mass.smul f.cp)).add (cap.smul f.cp)

def atCorner (f : Form) (s a : ℚ) : ℚ := f.ca * a + f.cs * s + f.c₀

def Cell.cornersOK (c : Cell) (f : Form) : Bool :=
  [(c.s₀, c.lo₀), (c.s₀, c.hi₀), (c.s₁, c.lo₁), (c.s₁, c.hi₁)].all
    fun (s, a) => decide (0 ≤ atCorner f s a)

def Cell.cornerGoal (c : Cell) (up : Form) : Form :=
  packingGoal (span.smul (1 / 9)) up (c.trim.smul (3 / 4))

def upperCap (entry : Form × Option Form) : List Form :=
  entry.2.toList.map fun row => row.add mass

def Cell.programCapOK (c : Cell) (up cap : Form) : Bool :=
  decide (cap.cp = 0 ∧ (c.cornerGoal up).cp ≤ 0) &&
    (c.cornersOK (atMass (c.cornerGoal up) cap) || c.cornersOK (floor.sub cap))

def Cell.checkCornerCaps (c : Cell) : Bool :=
  c.shapeOK && c.corner && !c.parity &&
    ordinaryBranches.all fun branch => upperArms.all fun entry =>
      (branch.caps ++ upperCap entry).any (c.programCapOK entry.1)

end Erdos361.Certificates.Row24UpperPacking
