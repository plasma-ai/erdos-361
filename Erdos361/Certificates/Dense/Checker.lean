module

public import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.Dense.Supports

/-!
# Kernel checker for the dense-prefix supports

Two checks together cover every admissible support of an order `d` and target `b`.

* `grow` lists the admissible supports with one more label, each as an increasing list,
  from those with one label fewer. Levels of supports given as data, starting from the
  empty support, pass the check when each level grows to the next and the last grows to
  nothing.
* `certOK` checks the certificate of one support: words over its labels whose labels sum
  to `b`, with nonnegative multipliers `a / scale` that load each label at most once, and
  enough total width to bring the prefix mass down to `B`. The exceptional supports pass
  without a certificate.

All arithmetic is `Nat` literal arithmetic, through `NQ` for fractions.
-/

@[expose] public section

namespace Erdos361.Certificates.Dense

/-- The certificate of one support. -/
structure Cert where
  /-- The support, as an increasing list of labels. -/
  support : List ℕ
  /-- The common denominator of the multipliers. -/
  scale : ℕ
  /-- The words, each as a list of labels with the numerator of its multiplier. -/
  words : List (List ℕ × ℕ)

namespace Kernel

/-- `x ∈ l`, on `Nat.beq`. -/
def mem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq x y || mem x l

/-- The number of copies of `x` in `l`, on `Nat.beq`. -/
def count (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq x y) (Nat.succ (count x l)) (count x l)

/-- The sum of a list, on `Nat.add`. -/
def sum : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.add x (sum l)

/-- No sum `x + y + r` with `x, y ∈ 0 :: r :: E` hits `b` modulo `d`: the new triple sums
when `r` joins the support `E`. -/
def extendsOK (d b : ℕ) (E : List ℕ) (r : ℕ) : Bool :=
  (0 :: r :: E).all fun x => (0 :: r :: E).all fun y =>
    !Nat.beq (Nat.mod (Nat.add (Nat.add x y) r) d) b

/-- The least label that may extend an increasing support. -/
def next : List ℕ → ℕ
  | [] => 1
  | [x] => Nat.succ x
  | _ :: l => next l

/-- The admissible supports that extend `E` by one label above its largest, in increasing
order of the new label. -/
def children (d b : ℕ) (E : List ℕ) : List (List ℕ) :=
  (List.range' (next E) (Nat.sub d (next E))).filterMap fun r =>
    cond (extendsOK d b E r) (some (E ++ [r])) none

/-- The admissible supports with one more label. -/
def grow (d b : ℕ) (level : List (List ℕ)) : List (List ℕ) :=
  level.flatMap (children d b)

/-- `Exceptional`, decided on an increasing list. -/
def exceptional (d : ℕ) (E : List ℕ) : Bool :=
  Nat.beq d 11 && (E == [9, 10] || E == [8, 9, 10])

/-- `LateEleven`, decided on an increasing list. -/
def lateEleven (d : ℕ) (E : List ℕ) : Bool :=
  Nat.beq d 22 && (E == [5, 7, 9, 11, 16, 18, 20] || E == [5, 7, 9, 11, 18, 20] ||
    E == [7, 9, 11, 16, 18, 20] || E == [7, 9, 11, 18, 20])

/-- The labels that carry word inequalities. -/
def labels (d : ℕ) (E : List ℕ) : List ℕ :=
  cond (lateEleven d E) (E.filter fun r => !Nat.beq r 11) E

/-- The least `1 ≤ h < d` with `h r ≡ b`. -/
def firstHit (d b r : ℕ) : Option ℕ :=
  (List.range' 1 (Nat.sub d 1)).find? fun h => Nat.beq (Nat.mod (Nat.mul h r) d) b

/-- `floorWidth`. -/
def floorWidth (d b r : ℕ) : NQ :=
  match firstHit d b r with
  | some h => NQ.ofFrac 1 h
  | none => ⟨0, 0⟩

/-- The total floor width of a list of labels. -/
def floorSum (d b : ℕ) : List ℕ → NQ
  | [] => ⟨0, 0⟩
  | r :: l => NQ.add (floorWidth d b r) (floorSum d b l)

/-- The load of label `r`, scaled by the common denominator. -/
def load (r : ℕ) : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2 (count r p.1)) (load r ps)

/-- The total floor width of the words, weighted by the multiplier numerators. -/
def wordFloors (d b : ℕ) : List (List ℕ × ℕ) → NQ
  | [] => ⟨0, 0⟩
  | p :: ps => NQ.add (NQ.nsmul p.2 (floorSum d b p.1)) (wordFloors d b ps)

/-- The total of the multiplier numerators. -/
def weight : List (List ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add p.2 (weight ps)

/-- `S`. -/
def anchor : NQ := NQ.ofFrac 921 3080

/-- `d B + A₀`, at the two orders. -/
def budget (d : ℕ) : NQ :=
  NQ.add (NQ.nsmul d (NQ.ofFrac 3 56)) (NQ.ofFrac 414127999 32541250000)

/-- `1 - δ_d`, at the two orders. -/
def wordBound (d : ℕ) : NQ := cond (Nat.beq d 11) (NQ.ofFrac 59 63) (NQ.ofFrac 83 85)

/-- `4/63 - δ_22`, the width of label 11 at a late-eleven support, and zero otherwise. -/
def lateWidth (d : ℕ) (E : List ℕ) : NQ := cond (lateEleven d E) (NQ.ofFrac 214 5355) ⟨0, 0⟩

end Kernel

open Kernel in
/-- The test of one support's certificate: positive scale, words over its labels whose
labels sum to `b`, load at most one on every label, and
`scale ((|E| + 1) S + ∑ v_c ∑_{r ∈ c} floor_r)` at most
`scale (d B + A₀ + late + ∑_r floor_r + (∑ v_c)(1 - δ_d))`, where `v_c` is the multiplier of
word `c`. The exceptional supports pass. -/
def certOK (d b : ℕ) (c : Cert) : Bool :=
  exceptional d c.support ||
    (Nat.blt 0 c.scale &&
      c.words.all (fun p => p.1.all (fun r => mem r (labels d c.support)) &&
        Nat.beq (Nat.mod (sum p.1) d) b) &&
      c.support.all (fun r => Nat.ble (load r c.words) c.scale) &&
      NQ.le
        (NQ.add (NQ.nsmul (Nat.mul c.scale (Nat.succ c.support.length)) Kernel.anchor)
          (wordFloors d b c.words))
        (NQ.add
          (NQ.nsmul c.scale
            (NQ.add (budget d) (NQ.add (lateWidth d c.support)
              (floorSum d b (labels d c.support)))))
          (NQ.nsmul (weight c.words) (wordBound d))))

end Erdos361.Certificates.Dense
