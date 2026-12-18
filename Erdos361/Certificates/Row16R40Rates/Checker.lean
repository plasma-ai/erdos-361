module

public import Erdos361.Certificates.Row15Rates.Checker

/-! # Exact arithmetic for the R40 pure projected rates -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Rates

open Row15Rates (Rate seats highOK)

/-- Cases whose support ranks require the physical arguments at orders seven and higher. -/
def physicalException (h e : ℕ) : Bool :=
  (h == 3 && [8, 11, 14, 17, 23, 26].contains e) ||
    (e == 7 && (h == 4 || h == 5))

/-- The low-order arithmetic, including the direct-target reduction at `(7,9)`. -/
def lowOK (h e : ℕ) (r : Rate) : Bool :=
  (60 % e == 0) || physicalException h e ||
    Nat.ble (cond (h == 7 && e == 9) 1 (seats h e) * r.cap.den) (e * r.cap.num)

/-- The arity record consists of the bounded integer table and the analytic join. -/
def rateOK (h : ℕ) (r : Rate) : Bool :=
  (List.range' 7 (r.firstLarge - 7)).all (fun e => lowOK h e r) && highOK h r

/-- Exhaust the requested arities from three through fifteen. -/
def allOK (data : List Rate) : Bool :=
  (List.range 13).all fun i => rateOK (i + 3) (data[i]?.getD ⟨NQ.ofNat 0, 0⟩)

end Erdos361.Certificates.Row16R40Rates
