module

public import Erdos361.Certificates.Kernel
public import Mathlib.Data.List.Range

/-! # Bounded-order rank checker for Certificate 6.D -/

@[expose] public section

namespace Erdos361.Certificates.Cert6D

/-- The rank witnesses associated with a single quotient order. -/
structure Index where
  /-- The quotient order. -/
  e : ℕ
  /-- The total rank of a paired choice. -/
  q0 : ℕ
  /-- The arities at ranks starting from one, with zero for a rank without a witness. -/
  arities : List ℕ

/-- The selected repeat arity at a one-based rank. -/
def Index.arity (i : Index) (j : ℕ) : ℕ := i.arities[j - 1]?.getD 0

/-- Bounded quotient orders missing some target in the class of multiples of 105. -/
def indexRange : List ℕ :=
  (List.range' 17 92 2).filter fun e => !Nat.beq (Nat.mod 105 e) 0

/-- The number of nonzero labels in a half-sized support. -/
def rankCount (e : ℕ) : ℕ := Nat.div (Nat.sub e 1) 2

/-- The admissible quotient divisors of a bounded order. -/
def divisors (e : ℕ) : List ℕ :=
  (List.range' 2 (Nat.sub e 1)).filter fun d =>
    Nat.beq (Nat.mod e d) 0 && !Nat.beq (Nat.mod 105 d) 0

/-- The required total rank in a quotient of order `d`. -/
def height (e d : ℕ) : ℕ :=
  cond (Nat.beq d e) (Nat.div (Nat.add e 1) 2) (Nat.div (Nat.sub d 1) 2)

/-- Check the full list of repeat arities over the admissible divisors. -/
def repeatsOK (i : Index) : Bool :=
  let D := divisors i.e
  (List.range (rankCount i.e)).all fun j =>
    let r := Nat.succ j
    let k := i.arity r
    Nat.beq k 0 || (Nat.ble 2 k && Nat.blt k (Nat.mul 4 i.e) &&
      D.all fun d => Nat.ble (height i.e d) (Nat.mul k (Nat.div (Nat.mul r d) i.e)))

/-- Check each pair of occupied ranks whose total is `q0`. -/
def pairsOK (i : Index) : Bool :=
  let D := divisors i.e
  let h := rankCount i.e
  (List.range h).all fun j =>
    let r := Nat.succ j
    let r' := Nat.sub i.q0 r
    Nat.blt h r' || D.all fun d =>
      Nat.ble (height i.e d) (Nat.add (Nat.div (Nat.mul r d) i.e) (Nat.div (Nat.mul r' d) i.e))

/-- The cutoff `11/26`. -/
def boundedCutoff : NQ := ⟨11, 25⟩

/-- The prefix bound `37/364`. -/
def boundedTarget : NQ := ⟨37, 363⟩

/-- The least scale charged to a rank of arity `k`, taking the minimum scale when `k = 0`. -/
def rankLower (lo ell : NQ) (k : ℕ) : NQ := NQ.max lo (NQ.divNat ell k)

/-- Accumulate rank charges using exposed structural recursion for kernel evaluation. -/
def scanCharges (lo ell : NQ) : List ℕ → NQ → List NQ
  | [], total => [total]
  | k :: ks, total => total :: scanCharges lo ell ks (NQ.add total (rankLower lo ell k))

/-- Prefix sums of all rank charges, starting at zero. -/
def charges (lo ell : NQ) (i : Index) : List NQ :=
  scanCharges lo ell i.arities (NQ.ofNat 0)

/-- Compare the two sides of the exact prefix bound with all costs on the right. -/
def prefixOKAt (cutoff lo budget paired : NQ) (ν r : ℕ) (charge : NQ) : Bool :=
  NQ.le (NQ.nsmul (Nat.succ ν) cutoff)
    (NQ.add (NQ.add (NQ.add budget lo) charge) (NQ.nsmul (Nat.sub ν r) paired))

/-- Check the exact envelope at every occupied prefix size. The charges are moved to the
right of the comparison to keep the calculation nonnegative. Each unpaired length can
occur at two prefix sizes, so they are checked together from one cumulative charge. -/
def boundsOKAt (cutoff target lo C : NQ) (i : Index) : Bool :=
  let ell := NQ.tsub (NQ.ofNat 1) C
  let paired := rankLower lo ell 2
  let budget := NQ.nsmul i.e target
  (charges lo ell i).zipIdx.all fun (charge, r) =>
    let other := Nat.sub (Nat.sub i.q0 r) 1
    Nat.blt i.q0 (Nat.succ (Nat.mul 2 r)) ||
      (prefixOKAt cutoff lo budget paired r r charge &&
        (Nat.blt (rankCount i.e) other || prefixOKAt cutoff lo budget paired other r charge))

/-- Validate the rank witnesses and the exact bounded-order envelope for one cell. -/
def indexOKAt (cutoff target lo C : NQ) (i : Index) : Bool :=
  Nat.ble (Nat.succ (rankCount i.e)) i.q0 && Nat.ble i.q0 (Nat.mul 2 (rankCount i.e)) &&
  Nat.beq i.arities.length (rankCount i.e) && NQ.le C (NQ.ofNat 1) &&
  repeatsOK i && pairsOK i && boundsOKAt cutoff target lo C i

/-- The bounded-order table at cutoff `11/26` and target `37/364`. -/
def indexOK (lo C : NQ) (i : Index) : Bool :=
  indexOKAt boundedCutoff boundedTarget lo C i

end Erdos361.Certificates.Cert6D
