module

public import Erdos361.Certificates.Kernel

/-! # Exact quotient rank rates for Row 15 -/

@[expose] public section

namespace Erdos361.Certificates.Row15Rates

/-- One rate and the first order where its analytic bound applies. -/
structure Rate where
  /-- The upper bound on the support proportion. -/
  cap : NQ
  /-- The lower endpoint of the orders covered by the analytic rank bound. -/
  firstLarge : ℕ

/-- The fixed points omitted by reflection in an even word. The target is even. -/
def correction (h e : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod h 2) 0) (cond (Nat.beq (Nat.mod e 2) 0) 2 1) 0

/-- The uniform saving from every even word, regardless of quotient parity. -/
def minCorrection (h : ℕ) : ℕ := cond (Nat.beq (Nat.mod h 2) 0) 1 0

/-- A physical exception at order seven. -/
def physicalException (h e : ℕ) : Bool :=
  Nat.beq e 7 && (Nat.beq h 4 || Nat.beq h 5)

/-- The already certified direct hits at order nine. -/
def orderNineException (h e : ℕ) : Bool :=
  Nat.beq e 9 && (Nat.beq h 6 || Nat.beq h 7)

/-- Kneser's bound on the support size, with the half-word correction. -/
def seats (h e : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.sub (Nat.sub e 2) (correction h e)) h)

/-- Check the scalar cap at one low order, leaving the order-seven physical branch to its proof. -/
def lowOK (h e : ℕ) (c : Rate) : Bool :=
  Nat.beq (Nat.mod 60 e) 0 || physicalException h e ||
    Nat.ble (Nat.mul (cond (orderNineException h e) 1 (seats h e)) c.cap.den) (Nat.mul e c.cap.num)

/-- Check nonnegative slope and the first order of the unbounded analytic branch. -/
def highOK (h : ℕ) (c : Rate) : Bool :=
  let w := Nat.mul h c.cap.num
  Nat.ble c.cap.den w &&
    Nat.ble (Nat.mul (Nat.sub (Nat.sub h 2) (minCorrection h)) c.cap.den)
      (Nat.mul c.firstLarge (Nat.sub w c.cap.den))

/-- Check one arity below its analytic threshold and at the analytic join. -/
def rateOK (h : ℕ) (c : Rate) : Bool :=
  (List.range' 7 (Nat.sub c.firstLarge 7)).all (fun e => lowOK h e c) && highOK h c

/-- Check the fixed range of 17 arities starting at four. -/
def allOK (data : List Rate) : Bool :=
  (List.range 17).all fun i => rateOK (4 + i) (data[i]?.getD ⟨NQ.ofNat 0, 0⟩)

end Erdos361.Certificates.Row15Rates
