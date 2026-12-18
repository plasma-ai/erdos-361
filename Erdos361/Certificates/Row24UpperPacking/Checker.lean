module

public import Erdos361.Certificates.Row24Signed.Checker

/-! # Upper packing cells and affine cost programs -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form Witness least cutoff mass ramp witnessOK allGatesOK)

structure Cell where
  s₀ : ℚ
  s₁ : ℚ
  lo₀ : ℚ
  hi₀ : ℚ
  lo₁ : ℚ
  hi₁ : ℚ
  divisor : ℕ
  parity : Bool
  zeroTrim : Bool
  unitSurplus : Bool
  corner : Bool
  archivedMargin : ℚ
  deriving Inhabited

def Cell.shapeOK (c : Cell) : Bool :=
  decide (61 / 140 ≤ c.s₀ ∧ c.s₀ < c.s₁ ∧ c.s₁ ≤ 4 / 9 ∧
    c.lo₀ ≤ c.hi₀ ∧ c.lo₁ ≤ c.hi₁ ∧ 0 < c.archivedMargin ∧
    (c.divisor = 8 ∨ c.divisor = 9))

def span : Form := cutoff.sub (least.smul 4)

def floor : Form := ramp.sub least

def beta : Form := ⟨0, 24 / 33, 0, 0, -7 / 33⟩

def gap : Form := ramp.sub beta

def shell : Form := (Form.const (1 / 9)).sub ramp

def trimRaw : Form := ((cutoff.sub least).smul 3).sub (.const 1)

def Cell.trim (c : Cell) : Form := if c.zeroTrim then .const 0 else trimRaw

def Cell.trapezoidRows (c : Cell) : List Form :=
  let m₀ := (c.lo₁ - c.lo₀) / (c.s₁ - c.s₀)
  let m₁ := (c.hi₁ - c.hi₀) / (c.s₁ - c.s₀)
  [cutoff.sub (.const c.s₀), (Form.const c.s₁).sub cutoff,
    least.sub ((cutoff.smul m₀).add (.const (c.lo₀ - m₀ * c.s₀))),
    ((cutoff.smul m₁).add (.const (c.hi₀ - m₁ * c.s₀))).sub least]

def orders : List ℕ := (List.range' 9 23).filter fun e => !(420 % e == 0)

def shortRank (e : ℕ) : ℕ := if e = 9 then 2 else (e + 1) / 3

def deficit (e : ℕ) : Form :=
  let k : ℚ := shortRank e
  ((span.smul k).sub (mass.smul e)).smul (1 / ((e : ℚ) * (k - 1)))

def deficitArms : List Form :=
  .const 0 :: (((span.smul (33 / 32)).sub (mass.smul 3)).smul (1 / 30)) :: orders.map deficit

def halfCount (e : ℕ) : ℕ := if e % 2 = 0 then 2 else 1

def donorRank (e k : ℕ) : ℕ := min k (e + 3 - 4 * k)

def upperArmsAt (e : ℕ) : List (Form × Option Form) :=
  ((List.range' 1 8).filter fun k =>
    decide (4 * k + halfCount e ≤ e + 2 ∧ 1 ≤ donorRank e k)).map fun k =>
      ((least.smul (((4 * k : ℕ) : ℚ) / e)).add mass,
        some (((span.sub gap).smul (donorRank e k / (e : ℚ))).sub mass))

def upperArms : List (Form × Option Form) :=
  (least, none) :: orders.flatMap upperArmsAt

structure Branch where
  caps : List Form
  top : Form
  unit : Bool
  stepTwo : Bool

def unitCaps : List Form :=
  [(((Form.const 1).sub (least.smul 9)).sub (gap.smul 7)).smul (1 / 9),
    ((least.smul 26).sub (.const (5 / 2))).smul (1 / 9)]

def anchorCaps : List Form :=
  [(((cutoff.add shell).sub (least.smul 4)).sub (gap.smul 2)).smul (1 / 4),
    (((least.smul 10).add (.const 2)).sub (((Form.const (4 / 9)).sub shell).smul 7)).smul (1 / 18),
    shell.smul (1 / 4)]

def ordinaryBranches : List Branch :=
  (anchorCaps.map fun cap => ⟨cap :: unitCaps, (least.add mass).add gap, true, false⟩) ++
  [⟨[span.smul (1 / 4)], least.add (mass.smul 4), false, false⟩,
   ⟨[span.smul (1 / 2), ((Form.const 1).sub (least.smul 9)).smul (1 / 16)],
     least.add (mass.smul 2), false, false⟩,
   ⟨[span.smul (1 / 3), (((least.smul 9).add (span.smul 6)).sub (.const 1)).smul (1 / 12)],
     (((Form.const 1).sub (least.smul 3)).add (mass.smul 12)).smul (1 / 6), false, false⟩,
   ⟨[span.smul (1 / 3), ((Form.const 1).sub (least.smul 9)).smul (1 / 21)],
     least.add (mass.smul 3), false, false⟩,
   ⟨[(span.sub gap).smul (1 / 2),
       (((Form.const 1).sub (least.smul 8)).sub (gap.smul 6)).smul (1 / 16),
       ((least.smul 22).sub (.const 2)).smul (1 / 16)],
     (least.add (mass.smul 2)).add gap, false, true⟩]

def Cell.branches (c : Cell) : List Branch :=
  ordinaryBranches.filter fun b => !(c.parity && b.stepTwo)

structure Program where
  constraints : List Form
  goal : Form

def branchBase (c : Cell) (b : Branch) : List Form :=
  c.trapezoidRows ++ [mass.sub floor,
    if c.zeroTrim then (Form.const 0).sub trimRaw else trimRaw] ++ b.caps.map (·.sub mass)

def branchCenter (b : Branch) : Form :=
  (b.top.sub ((Form.const 1).sub (cutoff.smul 2))).smul (1 / 2)

def trimArms (c : Cell) (b : Branch) : List (Form × Form) :=
  let center := branchCenter b
  let epsilon := c.trim
  [((Form.const 0).sub center, epsilon.smul (3 / 4)),
    (center, epsilon.smul (1 / 2)), (center, (epsilon.smul (3 / 4)).sub center)]

def packingGoal (d up trim : Form) : Form :=
  ramp.sub (Form.sum [mass.smul (13 / 16), (least.add d).smul (3 / 4), up.smul (3 / 16), trim])

/-- A named branch and the three trim pieces give affine programs in cutoff, scale and donor mass. -/
def programsForArms (c : Cell) (deficits : List Form) (uppers : List (Form × Option Form))
    (b : Branch) : List Program :=
  let restrict := b.unit && !c.unitSurplus
  (if restrict then [.const 0] else deficits).flatMap fun d =>
    (if restrict then [(least, none)] else uppers).flatMap fun (up, extra) =>
      (trimArms c b).map fun (arm, trim) =>
        ⟨branchBase c b ++ extra.toList ++ [arm], packingGoal d up trim⟩

def programsFor (c : Cell) (b : Branch) : List Program :=
  programsForArms c deficitArms upperArms b

def Cell.programs (c : Cell) : List Program := c.branches.flatMap (programsFor c)

inductive Proof where
  | bound (w : Witness)
  | empty (w : Witness)

def Program.check (p : Program) : Proof → Bool
  | .bound w => witnessOK p.constraints p.goal w
  | .empty w => witnessOK p.constraints (.const (-1)) w

def checkPrograms : List Program → List Proof → Bool
  | [], [] => true
  | p :: ps, w :: ws => p.check w && checkPrograms ps ws
  | _, _ => false

/-- Check the affine programs for the cell's selected donor options. -/
def Cell.checkProofs (c : Cell) (ws : List Proof) : Bool :=
  c.shapeOK && checkPrograms c.programs ws

/-- All deficit arms share their domain for a fixed branch, upper arm and trim. -/
structure Family where
  constraints : List Form
  goals : List Form

def familiesFor (c : Cell) (b : Branch) : List Family :=
  let restrict := b.unit && !c.unitSurplus
  (if restrict then [(least, none)] else upperArms).flatMap fun (up, extra) =>
    (trimArms c b).map fun (arm, trim) =>
      ⟨branchBase c b ++ extra.toList ++ [arm],
        (if restrict then [.const 0] else deficitArms).map fun d => packingGoal d up trim⟩

def Cell.families (c : Cell) : List Family := c.branches.flatMap (familiesFor c)

inductive FamilyProof where
  | bound (w : List Witness)
  | empty (w : Witness)

def Family.check (p : Family) : FamilyProof → Bool
  | .bound w => allGatesOK p.constraints p.goals w
  | .empty w => witnessOK p.constraints (.const (-1)) w

def checkFamilies : List Family → List FamilyProof → Bool
  | [], [] => true
  | p :: ps, w :: ws => p.check w && checkFamilies ps ws
  | _, _ => false

def Cell.checkFamilyProofs (c : Cell) (ws : List FamilyProof) : Bool :=
  c.shapeOK && checkFamilies c.families ws

end Erdos361.Certificates.Row24UpperPacking
