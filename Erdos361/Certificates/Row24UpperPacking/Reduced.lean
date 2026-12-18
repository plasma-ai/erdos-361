module

public import Erdos361.Certificates.Row24UpperPacking.Checker

/-! # Dominating packing arms for the Row 24 upper band -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form least mass)

def frontierDeficits : List Form := [.const 0, deficit 9, deficit 11]

def frontierRanks : List (ℕ × ℕ × ℕ) := [(11, 3, 2), (16, 4, 3), (17, 4, 4)]

def armCoefficient (e k : ℕ) : ℚ := (4 * k : ℕ) / (e : ℚ)

def capCoefficient (e j : ℕ) : ℚ := j / (e : ℚ)

def frontierArm (e k j : ℕ) : Form × Option Form :=
  ((least.smul (armCoefficient e k)).add mass,
    some (((span.sub gap).smul (capCoefficient e j)).sub mass))

def frontierUppers : List (Form × Option Form) :=
  (least, none) :: frontierRanks.map fun (e, k, j) => frontierArm e k j

def rankDominated (e k : ℕ) : Bool :=
  if 4 * k + halfCount e ≤ e + 2 ∧ 1 ≤ donorRank e k then
    frontierRanks.any fun (E, K, J) => decide
      (armCoefficient e k ≤ armCoefficient E K ∧
        capCoefficient e (donorRank e k) ≤ capCoefficient E J)
  else true

theorem frontierRanks_ok : orders.all (fun e => (List.range' 1 8).all (rankDominated e)) = true := by
  decide +kernel

def Cell.reducedPrograms (c : Cell) : List Program :=
  c.branches.flatMap (programsForArms c frontierDeficits frontierUppers)

end Erdos361.Certificates.Row24UpperPacking
