module

public import Erdos361.Certificates.Dense.Checker

/-! # Dense support certificates with cutoff-dependent mass objectives -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

/-- The mass objective at one cutoff. The budget absorbs the divisor times the
desired bound and any extra physical loss in the zero class. -/
structure Objective where
  /-- Physical counting cutoff. -/
  cutoff : NQ
  /-- Width budget in units of one residue class. -/
  budget : NQ

open Dense Dense.Kernel in
/-- The weighted target words use only allowed labels, hit the target, and load
each label at most once. -/
def wordsOK (d b : ℕ) (c : Cert) : Bool :=
  Nat.blt 0 c.scale &&
  c.words.all (fun p => p.1.all (fun r => mem r (labels d c.support)) &&
    Nat.beq (Nat.mod (sum p.1) d) b) &&
  c.support.all (fun r => Nat.ble (load r c.words) c.scale)

open Dense Dense.Kernel in
/-- The same dual pays for each listed objective. -/
def objectivesOK (d b : ℕ) (height : NQ) (objectives : List Objective) (c : Cert) : Bool :=
  let floors := floorSum d b (labels d c.support)
  let weightedFloors := wordFloors d b c.words
  let late := lateWidth d c.support
  let weightedHeight := NQ.nsmul (weight c.words) height
  objectives.all fun objective =>
    NQ.le
      (NQ.add (NQ.nsmul (Nat.mul c.scale (Nat.succ c.support.length)) objective.cutoff)
        weightedFloors)
      (NQ.add (NQ.nsmul c.scale (NQ.add objective.budget (NQ.add late floors))) weightedHeight)

open Dense Dense.Kernel in
/-- The order-eleven reflected comparisons are discharged separately. -/
def certOK (d b : ℕ) (height : NQ) (objectives : List Objective) (c : Cert) : Bool :=
  exceptional d c.support || (wordsOK d b c && objectivesOK d b height objectives c)

end Erdos361.Certificates.T6Dense
