module

public import Erdos361.Certificates.Row25High.Mixed

/-! # Direct four- and five-window certificates for Row 25 -/

@[expose] public section

namespace Erdos361.Certificates.Row25Upper

open Row25High

/-- One checked pure comparison at the original period. -/
structure PureChoice where
  arity : ℕ
  trim : ℚ
  cap : ℚ

/-- The form of the bound for the first two windows below the top. -/
inductive MiddleChoice where
  | paired
  | separate (first second : Option PureChoice)

/-- The form of the bound for the top window and the third window below it. -/
inductive OuterChoice where
  | standard (ratio cap : ℚ)
  | packed

/-- An accepted direct cell of the upper ratio cover. -/
structure DirectCell where
  cell : Cell
  middle : MiddleChoice
  short : PureChoice
  outer : OuterChoice

/-- The first separate bound is a pure row or the sharpened fivefold row. -/
def firstOK (c : Cell) : Option PureChoice → Bool
  | some p => pureOK c 1 p.arity p.trim p.cap
  | none => c.affineOK ⟨5, -6, -1⟩ && c.affineOK ⟨6, -9, -1⟩

/-- The second separate bound is a pure row or the coarse sevenfold row. -/
def secondOK (c : Cell) : Option PureChoice → Bool
  | some p => pureOK c 2 p.arity p.trim p.cap
  | none => c.affineOK ⟨7, -15, -1⟩ && c.affineOK ⟨8, -20, -1⟩ &&
      c.affineOK ⟨9, -(405 / 16), -1⟩

/-- The cost of the first separate window. -/
def firstCost (c : Cell) (p : Option PureChoice) : ℚ :=
  (p.map PureChoice.cap).getD (c.scaleHi / 5)

/-- The cost of the second separate window. -/
def secondCost (c : Cell) (p : Option PureChoice) : ℚ :=
  (p.map PureChoice.cap).getD (5 * c.scaleHi / 32)

/-- The cost of the combined middle windows. -/
def middleCost (c : Cell) : MiddleChoice → ℚ
  | .paired => max (c.scaleHi / 3) (c.maxAt ⟨1, -1, -(1 / 6)⟩)
  | .separate p q => firstCost c p + secondCost c q

/-- The separate middle caps satisfy their budget and cost comparisons. -/
def middleOK (c : Cell) : MiddleChoice → Bool
  | .paired => true
  | .separate p q => firstOK c p && secondOK c q

/-- The cost of the combined outer windows. -/
def outerCost (c : Cell) (C : ℚ) : OuterChoice → ℚ
  | .standard _ cap => cap / 4 + 3 * C / 4
  | .packed => max (c.scaleHi / 4 + 3 * C / 4)
      (67 * c.scaleHi / 256 + max 0 (1 - c.zLo * c.sLo / (4 * c.hostBound 3)) * C)

/-- The outer word uses four unchanged top slots and one short slot. -/
def outerOK (c : Cell) : OuterChoice → Bool
  | .standard ratio cap => mixed41OK c 3 ratio cap
  | .packed => pairFits c 0 3 4 1 && decide (0 < c.hostBound 3)

/-- The bottom bin's site cost, zero on the four-window side. -/
def tailCost (c : Cell) : ℚ := c.maxAt ⟨1, -5, 0⟩

/-- The four- and five-window regions meet at ratio one fifth. -/
def geometryOK (c : Cell) : Bool :=
  decide (41 / 180 ≤ c.sLo ∧ c.sLo < c.sHi ∧ c.sHi ≤ 47 / 200 ∧
    1593 / 8000 ≤ c.zLo ∧ c.zLo < c.zHi ∧ c.zHi ≤ 1 / 4 ∧
    ((c.size = 4 ∧ 1 / 5 ≤ c.zLo) ∨ (c.size = 5 ∧ c.zHi ≤ 1 / 5)))

/-- The cap of the trimmed second-window word, maximized over both affine alternatives. -/
def trimmedSecondCost (c : Cell) : ℚ :=
  max (67 * c.scaleHi / 64) (c.maxAt ⟨5, 67 / 64 - 3, -1⟩)

/-- The geometric gates, word rows and exact objective comparison of a direct cell. -/
def DirectCell.valid (D : DirectCell) : Bool :=
  let c := D.cell
  geometryOK c && middleOK c D.middle && pureOK c 3 D.short.arity D.short.trim D.short.cap &&
    outerOK c D.outer &&
    decide (middleCost c D.middle + outerCost c D.short.cap D.outer + tailCost c ≤ c.goal)

end Erdos361.Certificates.Row25Upper
