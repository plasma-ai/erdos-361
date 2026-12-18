module

public import Erdos361.Certificates.Row16R40Envelope.Checker

/-! # Prefix admissions used by the R40 trim certificates -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Envelope

/-- The limiting inclusive zero-prefix conductor for one feasible Lev type. -/
def conductor (p z : NQ) (d k : ℕ) : NQ :=
  NQ.nsmul k ((NQ.nsmul 2 p).tsub (NQ.nsmul ((k + 1) * d) z))

/-- An eligible normalized target for a compatible modulus. -/
def targetOK (d b : ℕ) : Bool :=
  (d % b == 0) && (b % (d.gcd 60) == 0)

/-- Check the remaining prefix width at this conductor type. -/
def conductorOK (u p z : NQ) (d k : ℕ) : Bool :=
  let C := conductor p z d k
  let B := (NQ.ofNat 1).tsub C
  (NQ.nsmul 2 u).lt B &&
    (if d = 7 then (NQ.nsmul 3 u).lt B && C.lt (NQ.ofFrac 1 4)
     else if d = 8 then (u.max ((NQ.nsmul 3 u).tsub (B.divNat 2))).le (NQ.ofFrac 2 5)
     else ((List.range' 1 (d - 1)).filter (targetOK d)).all
        fun b => (score d b (d - 1) d u B).le (NQ.ofFrac d 20))

/-- Check only the Lev types that can fit the strict density and span inequality. -/
def orderPrefixOK (u p z : NQ) (d k : ℕ) : Bool :=
  if (NQ.nsmul (d * k) z).lt p then conductorOK u p z d k else true

/-- The prefix admission includes the scalar conductor bound and every compatible
modulus from seven to twenty, at both possible positive Lev parameters. -/
def prefixOK (u p z : NQ) : Bool :=
  (NQ.ofNat 0).lt z && p.lt (NQ.nsmul 21 z) &&
    ((((p.mul p).div z).tsub p).add (z.divNat 4)).lt (NQ.ofNat 1) &&
    ((List.range' 7 14).filter fun d => !(60 % d == 0)).all
      fun d => [1, 2].all (orderPrefixOK u p z d)

/-- Validate the positive prefix records used by the cutoff cover. -/
def prefixesOK (records : List (NQ × NQ × NQ)) : Bool :=
  records.all fun r => prefixOK r.1 r.2.1 r.2.2

end Erdos361.Certificates.Row16R40Envelope
