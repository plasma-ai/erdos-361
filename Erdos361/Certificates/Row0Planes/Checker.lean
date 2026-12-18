module

public import Erdos361.Certificates.Row0Planes.Rows

/-! # Exact checker for the planar duals -/

@[expose] public section

namespace Erdos361.Certificates.Row0Planes

/-- A step, a scale index and the weighted named rows of one case. -/
abbrev PlaneCase := ℕ × ℕ × List (Spec × NQ)

/-- Sum a rational quantity over the weighted rows in kernel arithmetic. -/
def sumW (f : Spec × NQ → NQ) : List (Spec × NQ) → NQ
  | [] => NQ.ofNat 0
  | w :: ws => NQ.add (f w) (sumW f ws)

/-- The total coefficient of variable `j` in a sparse form. -/
def coeff (j : ℕ) : List (ℕ × NQ) → NQ
  | [] => NQ.ofNat 0
  | t :: ts => cond (Nat.beq t.1 j) (NQ.add t.2 (coeff j ts)) (coeff j ts)

/-- Every variable of the row has index below `N`. -/
def rowIndicesOK (N : ℕ) (r : LinRow) : Bool :=
  r.pos.all (fun t => Nat.blt t.1 N) && r.neg.all (fun t => Nat.blt t.1 N)

/-- Check that the weighted rows belong to the case, load each line mass at least once and
every other variable nonnegatively, and have weighted bound at most `1/30`. -/
def caseOK (q z d k : ℕ) (ws : List (Spec × NQ)) : Bool :=
  ws.all (fun w => w.1.ok q z d && rowIndicesOK (2 * q + 1) (w.1.row q z k d)) &&
  (List.range (2 * q + 1)).all (fun j =>
    NQ.le (NQ.add (sumW (fun w => NQ.mul w.2 (coeff j (w.1.row q z k d).neg)) ws)
        (cond (Nat.blt j q) (NQ.ofNat 1) (NQ.ofNat 0)))
      (sumW (fun w => NQ.mul w.2 (coeff j (w.1.row q z k d).pos)) ws)) &&
  NQ.le (sumW (fun w => NQ.mul w.2 (w.1.row q z k d).bpos) ws)
    (NQ.add ⟨1, 29⟩ (sumW (fun w => NQ.mul w.2 (w.1.row q z k d).bneg) ws))

/-- The steps of the zero line: large doubling, the twelve small steps that need not divide
the target, and every step from 32 on. -/
def steps : List ℕ := [0, 8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31, 32]

/-- The steps of a zero line of small doubling. -/
def smallSteps : List ℕ := steps.tail

/-- The cases of one line count and zero position, by step of `ds` and then scale index
`5 ≤ K ≤ 21`. -/
def caseKeys (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.flatMap fun d => (List.range 17).map fun i => (d, i + 5)

/-- Check that the list covers every step of `ds` and scale index, and that every case passes. -/
def casesOK (q z : ℕ) (ds : List ℕ) (cs : List PlaneCase) : Bool :=
  (cs.map fun c => (c.1, c.2.1)) == caseKeys ds && cs.all (fun c => caseOK q z c.1 c.2.1 c.2.2)

end Erdos361.Certificates.Row0Planes
