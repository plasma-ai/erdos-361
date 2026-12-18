module

public import Erdos361.Certificates.Row24Signed.X7Geometry

/-! # Donor-type certificates for lower packing -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

structure X7Type where
  d : ℕ
  k : ℕ
  residue : ℕ
  deriving DecidableEq

def x7Types : List X7Type :=
  [⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨1, 3, 0⟩, ⟨1, 4, 0⟩, ⟨1, 5, 0⟩,
    ⟨2, 1, 0⟩, ⟨2, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩,
    ⟨3, 1, 0⟩, ⟨3, 1, 1⟩, ⟨3, 1, 2⟩,
    ⟨4, 1, 0⟩, ⟨4, 1, 1⟩, ⟨4, 1, 2⟩, ⟨4, 1, 3⟩,
    ⟨5, 1, 0⟩, ⟨5, 1, 1⟩, ⟨5, 1, 2⟩, ⟨5, 1, 3⟩, ⟨5, 1, 4⟩]

def x7NonSurvivors : List X7Type :=
  [⟨1, 2, 0⟩, ⟨1, 5, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩,
    ⟨3, 1, 0⟩, ⟨3, 1, 1⟩, ⟨3, 1, 2⟩, ⟨4, 1, 0⟩,
    ⟨5, 1, 0⟩, ⟨5, 1, 1⟩, ⟨5, 1, 2⟩, ⟨5, 1, 3⟩, ⟨5, 1, 4⟩]

def X7Type.left (ty : X7Type) (h : ℕ) : Form :=
  ((least.smul h).add (span.smul (2 * ty.k))).sub (mass.smul (ty.k * (ty.k + 1) * ty.d))

def X7Type.right (ty : X7Type) (h : ℕ) : Form :=
  ((least.smul h).add (span.smul ((h : ℚ) - 2 * ty.k))).add (mass.smul (ty.k * (ty.k + 1) * ty.d))

def X7Type.arities (ty : X7Type) : List ℕ :=
  (List.range' (2 * ty.k) (11 - 2 * ty.k)).filter (fun h => decide (h * ty.residue % ty.d = 0))

def X7Type.cut (ty : X7Type) (q h : ℕ) : Form :=
  if h < q then (Form.const 1).sub (ty.right h) else (ty.left h).sub (.const 1)

def Cell.x7Constraints (c : Cell) (ty : X7Type) (q : ℕ) : List Form :=
  [cutoff.sub (.const c.sLo), (Form.const c.sHi).sub cutoff,
    least.sub ((cutoff.smul c.aLoSlope).add (.const c.aLoConst)),
    ((cutoff.smul c.aHiSlope).add (.const c.aHiConst)).sub least,
    span.sub (mass.smul (ty.d * ty.k)), (mass.smul (ty.d * (ty.k + 1))).sub span,
    (cutoff.sub (least.smul 4)).sub span, mass.sub (ramp.sub least),
    (Form.const 1).sub mass, (Form.const 1).sub span] ++
  ty.arities.map (ty.cut q) ++ [least, cutoff, mass, span]

def x7Tau : Form := (least.smul (7 / 4)).add (.const (1 / 4))

def x7Excess : Form := ((least.add cutoff).sub x7Tau).sub ramp

def X7Type.shellGates (ty : X7Type) : List Form :=
  let l := (Form.const 1).sub (ty.right 5)
  let r := (Form.const 1).sub (ty.left 5)
  let cost := x7Excess.smul ty.d
  [(cutoff.sub x7Tau).sub cost, (cutoff.sub l).sub cost, (r.sub x7Tau).sub cost, (r.sub l).sub cost]

inductive X7Evidence where
  | floor (witness : Witness)
  | base (atTau bound : Witness)
  | shell (atTau : Witness) (bounds : List Witness)

def X7Evidence.ok (c : Cell) (ty : X7Type) (q : ℕ) : X7Evidence → Bool
  | .floor ws => witnessOK (c.x7Constraints ty q) ((ramp.sub least).sub mass) ws
  | .base wt wb =>
    Nat.ble ty.k 2 && witnessOK (c.x7Constraints ty q) (cutoff.sub x7Tau) wt &&
      witnessOK (c.x7Constraints ty q) ((Form.const 0).sub x7Excess) wb
  | .shell wt ws =>
    Nat.ble ty.k 2 && witnessOK (c.x7Constraints ty q) (cutoff.sub x7Tau) wt &&
      allGatesOK (c.x7Constraints ty q ++ [x7Excess]) ty.shellGates ws

structure X7Strip (types : List X7Type) where
  cell : Cell
  evidenceAt : X7Type → ℕ → X7Evidence
  checked : ∀ ty ∈ types, ∀ q ≤ 11, (evidenceAt ty q).ok cell ty q = true

end Erdos361.Certificates.Row24Signed
