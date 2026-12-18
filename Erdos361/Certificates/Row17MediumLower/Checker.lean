module

public import Erdos361.Certificates.Kernel

/-! # Exact checks for the lower middle-minimum band of Row 17 -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumLower

/-- Every divisor with a nonzero target passes the projected triple threshold. -/
def tripleHitOK (e k : ℕ) : Bool :=
  (List.range' 1 e).all fun d =>
    !Nat.beq (Nat.mod e d) 0 || Nat.beq (Nat.mod 60 d) 0 ||
      Nat.ble (Nat.add d 2) (Nat.mul 3 (Nat.div (Nat.sub (Nat.add (Nat.mul k d) e) 1) e))

/-- Top support fraction after charging five twelfths when a triple is certified. -/
def top (e k : ℕ) : NQ :=
  ((NQ.ofNat k).tsub (cond (tripleHitOK e k) (NQ.ofFrac 5 12) (NQ.ofNat 0))).divNat e

/-- The exact ramp at a cutoff used by the closed-band comparison. -/
def ramp (s : NQ) : NQ :=
  (((NQ.ofNat 3).mul s).tsub (NQ.ofFrac 1 2)).divNat 7

/-- Check the affine sum plus the positive part of the bottom width. -/
def cornerOK (q r a s : NQ) : Bool :=
  NQ.le ((q.mul a).add (r.mul (s.tsub ((NQ.ofNat 3).mul a)))) (ramp s)

/-- Check the four corners of the upper minimum rectangle in this cutoff band. -/
def rectangleOK (q r : NQ) : Bool :=
  cornerOK q r (NQ.ofFrac 1 9) (NQ.ofFrac 13 36) &&
    cornerOK q r (NQ.ofFrac 1 9) (NQ.ofFrac 3 8) &&
    cornerOK q r (NQ.ofFrac 1 8) (NQ.ofFrac 13 36) &&
    cornerOK q r (NQ.ofFrac 1 8) (NQ.ofFrac 3 8)

/-- One mixed support-size pair, with the two relevant fourfold bounds. -/
def mixedOK (e k₀ k₁ : ℕ) : Bool :=
  let t := top e k₀
  let w := NQ.ofFrac k₁ e
  NQ.le (t.add (w.min (NQ.ofFrac 2 7))) (NQ.ofFrac 37 56) &&
    rectangleOK (t.add (w.min (NQ.ofFrac 1 4))) w

/-- All allowed mixed support sizes at one quotient order. -/
def orderOK (e : ℕ) : Bool :=
  Nat.beq (Nat.mod 60 e) 0 ||
    (List.range' 1 (Nat.div (Nat.sub e 1) 2)).all fun k₀ =>
      (List.range' 1 (cond (Nat.ble k₀ (Nat.sub (Nat.add e 1) (Nat.mul 2 k₀)))
        k₀ (Nat.sub (Nat.add e 1) (Nat.mul 2 k₀)))).all (mixedOK e k₀)

/-- The small fourfold orders satisfy the same two-sevenths cap. -/
def fourfoldOK : Bool :=
  (List.range' 7 7).all fun e => Nat.beq (Nat.mod 60 e) 0 ||
    Nat.ble (Nat.mul 7 (Nat.div (Nat.add e 2) 4)) (Nat.mul 2 e)

end Erdos361.Certificates.Row17MediumLower
