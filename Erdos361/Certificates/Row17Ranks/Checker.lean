module

public import Erdos361.Certificates.Ranks.Checker
import Init.Data.List.Scan.Lemmas

/-! # Finite higher-order rank records for Row 17 -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- A pivot for the complementary pairs and an integer unit for all singleton costs. -/
structure OrderRecord where
  /-- The common rank sum of every paired rank. -/
  pivot : ℕ
  /-- The denominator used to sum singleton credits in one pass. -/
  scale : ℕ

/-- The maximum number of nonzero labels in the half-support rank estimate. -/
def maxRanks (e : ℕ) : ℕ := Nat.div (Nat.sub e 1) 2

/-- The number of initial occupied ranks without a partner. -/
def unpaired (m p : ℕ) : ℕ :=
  let u := Nat.sub (Nat.sub p m) 1
  cond (Nat.ble m u) m u

/-- One rounded-down singleton credit, in units of `1/D`. -/
def scaledCredit (ds : List ℕ) (e D j : ℕ) : ℕ :=
  let q := Ranks.singleCredit ds e j
  Nat.div (Nat.mul D q.num) q.den

/-- List of running totals, including the initial subtotal. -/
def scanCredits (subtotal : ℕ) : List ℕ → List ℕ
  | [] => [subtotal]
  | x :: xs => subtotal :: scanCredits (Nat.add subtotal x) xs

/-- Cumulative credits; `prefixCredits ... [j]` is the cost for ranks `1` through `j`. -/
def prefixCredits (ds : List ℕ) (e D : ℕ) : List ℕ :=
  scanCredits 0 ((List.range' 1 (maxRanks e)).map (scaledCredit ds e D))

private theorem scanCredits_eq (subtotal : ℕ) (xs : List ℕ) :
    scanCredits subtotal xs = xs.scanl Nat.add subtotal := by
  induction xs generalizing subtotal with
  | nil => simp [scanCredits]
  | cons x xs ih => rw [scanCredits, List.scanl_cons, ih]

/-- The integer checker uses the usual cumulative list scan. -/
theorem prefixCredits_eq (ds : List ℕ) (e D : ℕ) :
    prefixCredits ds e D = ((List.range' 1 (maxRanks e)).map (scaledCredit ds e D)).scanl Nat.add 0 :=
  scanCredits_eq _ _

/-- Check one paired-rank pivot against all possible occupied pairs at this order. -/
def pivotOK (ds : List ℕ) (e p : ℕ) : Bool :=
  let M := maxRanks e
  Nat.ble (Nat.succ M) p && (List.range' 1 M).all fun j =>
    let k := Nat.sub p j
    !Nat.ble k M || Ranks.pairOK ds e j k

/-- The summed singleton credit and the balanced pair credit, in budget units. -/
def weight (pref : List ℕ) (D p m : ℕ) : NQ :=
  let u := unpaired m p
  (NQ.ofFrac (pref[u]?.getD 0) D).add (NQ.ofFrac (Nat.sub m u) 2)

/-- Check the affine score at the two endpoints of the full row. -/
def endpointsOK (e m : ℕ) (cost : NQ) : Bool :=
  Ranks.capOK e m (NQ.ofFrac 13 36) (NQ.ofFrac 13 24) (NQ.ofNat 0) (NQ.ofFrac 1 12) cost &&
    Ranks.capOK e m (NQ.ofFrac 2 5) (NQ.ofFrac 13 24) (NQ.ofNat 0) (NQ.ofFrac 1 10) cost

/-- Check every occupied rank count with a shared pivot and shared prefix credits. -/
def orderOK (e : ℕ) (r : OrderRecord) : Bool :=
  let ds := Ranks.quotients 60 e
  let pref := prefixCredits ds e r.scale
  Nat.blt 0 r.scale && pivotOK ds e r.pivot &&
    (List.range (Nat.succ (maxRanks e))).all fun m => endpointsOK e m (weight pref r.scale r.pivot m)

/-- A checked chunk has every consecutive odd order, allowing orders dividing sixty to be skipped. -/
def ordersOK (first : ℕ) (data : List OrderRecord) : Bool :=
  (List.range data.length).all fun i =>
    let e := Nat.add first (Nat.mul 2 i)
    Nat.beq (Nat.mod 60 e) 0 || orderOK e (data[i]?.getD ⟨0, 0⟩)

end Erdos361.Certificates.Row17Ranks
