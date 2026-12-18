module

public import Erdos361.Certificates.Dense.Checker
public import Erdos361.Certificates.Row17Dense.Statements

/-!
# Kernel checker for order-seven dense-prefix packing

Enumerate increasing supports by levels, extending each by a larger label whose new
pairs avoid the target. Compute pure-word credits from the residual unit capacity.
The data stream contains only the mixed words at supports where pure words fall short.
-/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

/-- The mixed words of one certificate, with integer numerators over a common scale. -/
structure Cert where
  /-- Positive common denominator. -/
  scale : ℕ
  /-- Each word and its nonnegative multiplier numerator. -/
  words : List (List ℕ × ℕ)

namespace Kernel

open Dense.Kernel (next mem sum load firstHit floorWidth weight)

/-- Test all the new two-slot sums created by adding `r`. -/
def extendsOK (d b : ℕ) (E : List ℕ) (r : ℕ) : Bool :=
  (0 :: r :: E).all fun x => !Nat.beq (Nat.mod (Nat.add x r) d) b

/-- Children are the valid supports obtained by adding one larger label. -/
def children (d b : ℕ) (E : List ℕ) : List (List ℕ) :=
  (List.range' (next E) (Nat.sub d (next E))).filterMap fun r =>
    cond (extendsOK d b E r) (some (E ++ [r])) none

/-- All admissible supports with the specified number of positive labels. -/
def level (d b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (level d b k).flatMap (children d b)

/-- The exact exceptional support. -/
def exceptional (d b : ℕ) (E : List ℕ) : Bool :=
  Nat.beq d 14 && Nat.beq b 2 && E == [3, 5, 7, 10, 12]

/-- The order-dependent ceiling evaluated on kernel rationals. -/
def ceilingQ (d : ℕ) : NQ :=
  NQ.tsub (NQ.add (NQ.ofFrac 1679 (Nat.mul 1600 d)) (NQ.ofFrac d 1679)) (NQ.ofFrac 1 20)

/-- Test the analytical inequality at one corner of the cutoff and missing-height box. -/
def cornerOK (d size : ℕ) (g s z : NQ) : Bool :=
  NQ.le (NQ.add (NQ.add (NQ.nsmul (Nat.succ size) s) (NQ.ofFrac d 14)) (NQ.mul z g))
    (NQ.add (NQ.add (NQ.mul (NQ.ofFrac (Nat.mul 3 d) 7) s) (NQ.mul z (NQ.ofFrac 1 2))) g)

/-- The four corners suffice because the inequality is affine at fixed packing. -/
def cornersOK (d size : ℕ) (g : NQ) : Bool :=
  cornerOK d size g (NQ.ofFrac 13 36) (NQ.ofNat 0) &&
  cornerOK d size g (NQ.ofFrac 2 5) (NQ.ofNat 0) &&
  cornerOK d size g (NQ.ofFrac 13 36) (ceilingQ d) &&
  cornerOK d size g (NQ.ofFrac 2 5) (ceilingQ d)

/-- The scaled packing weight from the capacity left for pure words. -/
def residualGain (d b : ℕ) (c : Cert) : List ℕ → NQ
  | [] => NQ.ofNat 0
  | r :: E => NQ.add (NQ.nsmul (Nat.sub c.scale (load r c.words)) (floorWidth d b r))
      (residualGain d b c E)

/-- Add the submitted mixed word weights and the inferred pure word weights. -/
def gain (d b : ℕ) (E : List ℕ) (c : Cert) : NQ :=
  NQ.divNat (NQ.add (NQ.ofNat (weight c.words)) (residualGain d b c E)) c.scale

/-- A certificate using only the inferred pure words. -/
def pureCert : Cert := ⟨1, []⟩

/-- The pure words settle this support without consuming data. -/
def pureOK (d b : ℕ) (E : List ℕ) : Bool :=
  !exceptional d b E && cornersOK d E.length (gain d b E pureCert)

/-- Test word validity and unit load. -/
def packingOK (d b : ℕ) (E : List ℕ) (c : Cert) : Bool :=
  Nat.blt 0 c.scale &&
    c.words.all (fun p => p.1.all (fun r => mem r E) && Nat.beq (Nat.mod (sum p.1) d) b) &&
    E.all (fun r => Nat.ble (load r c.words) c.scale)

/-- The exceptional calculation keeps the cost of residue 7 outside the packing. -/
def customOK (d b : ℕ) (E : List ℕ) (c : Cert) : Bool :=
  if exceptional d b E then
    let L := E.filter fun r => !Nat.beq r 7
    packingOK d b L c && NQ.le (NQ.ofNat 1) (gain d b L c)
  else
    packingOK d b E c && cornersOK d E.length (gain d b E c)

/-- Verify an entire level, consuming data only when pure words are insufficient. -/
def checkRows (d b : ℕ) : List (List ℕ) → List Cert → Bool
  | [], cs => cs.isEmpty
  | E :: rows, cs =>
    if pureOK d b E then checkRows d b rows cs else
      match cs with
      | [] => false
      | c :: rest => customOK d b E c && checkRows d b rows rest

end Kernel
end Erdos361.Certificates.Row17Dense
