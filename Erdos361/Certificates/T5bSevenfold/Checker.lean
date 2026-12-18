module

public import Erdos361.Certificates.A15Powers.Checker
public import Erdos361.Certificates.T6TripledWidths.TripleSearch

/-!
# The moving sevenfold gate: ranks, tails and closures

A violation of `z(t) ≤ β a` at `t ≤ cap` with `7t ≤ 1 + a` and `low ≤ a ≤ high` fixes a
quotient of order `e ∤ D` whose input support `Q ∋ 0` has `j` labels with `β e < j` and
`7 j ≤ e + 5`, and whose sevenfold sums omit the target. With the deficit
`δ = j - β e` at most `1/2`, every pair of inputs has occupancy at least `P = 2 - 2δ`, so `hQ`
has tails from the `A15Powers.height` of the gate with pair `P` and fixed sample `cap`. A rank
is closed by the integrated bound, which credits the nested tails `hQ`, `2 ≤ h ≤ 7`, with their
Kneser sizes `h(j - 1) + 1` at the suffix maxima of their floors, or by a search listing every
support of every normalized target, each scored by `A15Powers.supportScoreOK`. Widths are counted
at the cutoff against `bench · e`.
-/

@[expose] public section

namespace Erdos361.Certificates.T5bSevenfold

open A15Powers T6TripledWidths

/-- A sevenfold gate `z(t) ≤ β a` on the multiples of `modulus`. -/
structure Spec where
  /-- The targets are multiples of `modulus`. -/
  modulus : ℕ
  /-- The numerator of the rate `β`. -/
  rateNum : ℕ
  /-- The denominator of the rate `β`. -/
  rateDen : ℕ
  /-- The least scale. -/
  low : NQ
  /-- The greatest scale. -/
  high : NQ
  /-- The counting cutoff. -/
  cutoff : NQ
  /-- An upper bound for the window `t`. -/
  cap : NQ
  /-- The benchmark for the profile at the cutoff. -/
  bench : NQ
  /-- Orders left to the caller. -/
  excluded : List ℕ

/-- Every rank has a smaller order. -/
def Spec.orderBound (G : Spec) : ℕ := 5 * G.rateDen / (7 * G.rateNum - G.rateDen) + 1

/-- The order does not divide the modulus, `β e < j` and `7 j ≤ e + 5`. -/
def Spec.isRank (G : Spec) (e j : ℕ) : Bool :=
  !Nat.beq (G.modulus % e) 0 && Nat.blt (G.rateNum * e) (G.rateDen * j) &&
    Nat.ble (7 * j) (e + 5)

/-- The ranks `(e, j)` of a violation. -/
def Spec.ranks (G : Spec) : List (ℕ × ℕ) :=
  (List.range G.orderBound).flatMap fun e => ((List.range (e + 1)).filter (G.isRank e)).map (e, ·)

/-- The deficit `j - β e` is at most `1/2`. -/
def Spec.ordinary (G : Spec) (e j : ℕ) : Bool :=
  Nat.ble (G.rateDen * (2 * j - 1)) (2 * G.rateNum * e)

/-- The pair occupancy `2 - 2(j - β e)`. -/
def Spec.pair (G : Spec) (e j : ℕ) : NQ :=
  NQ.ofFrac (2 * G.rateDen + 2 * G.rateNum * e - 2 * G.rateDen * j) G.rateDen

/-- The gate of a rank and target: tails of `hQ` for `h ≤ e` from the sample `cap`, widths at
the cutoff, total `bench · e`. -/
def Spec.gate (G : Spec) (e b j : ℕ) : Gate :=
  ⟨e, b, 7, e, G.low, G.high, G.pair e j, G.cutoff, NQ.mul G.bench (NQ.ofNat e), some G.cap⟩

/-- The floor of the tail of `hQ`, clipped to `[low, cutoff]`. -/
def Spec.level (G : Spec) (e j h : ℕ) : NQ :=
  NQ.min G.cutoff (NQ.max G.low (NQ.tsub (NQ.ofNat 1) (height (G.gate e 0 j) h)))

/-- The largest level of the tails `hQ, ..., (h + n - 1)Q`, and the least scale past them. -/
def Spec.top (G : Spec) (e j : ℕ) : ℕ → ℕ → NQ
  | _, 0 => G.low
  | h, n + 1 => NQ.max (G.level e j h) (G.top e j (h + 1) n)

/-- The credits `Σ (top h - top (h + 1)) (h (j - 1) + 1)` of the tails `hQ, ..., (h + n - 1)Q`. -/
def Spec.credits (G : Spec) (e j : ℕ) : ℕ → ℕ → NQ
  | _, 0 => NQ.ofNat 0
  | h, n + 1 => NQ.add (NQ.mul (NQ.tsub (G.top e j h (n + 1)) (G.top e j (h + 1) n))
      (NQ.ofNat (h * (j - 1) + 1))) (G.credits e j (h + 1) n)

/-- The integrated bound with the tails `2Q, ..., 7Q`: `e (cutoff - low) ≤ bench · e + credits`. -/
def Spec.integralOK (G : Spec) (e j : ℕ) : Bool :=
  G.ordinary e j && NQ.le (NQ.mul (NQ.ofNat e) (NQ.tsub G.cutoff G.low))
    (NQ.add (NQ.mul G.bench (NQ.ofNat e)) (G.credits e j 2 6))

/-- The normalized targets of an order: its divisors `t < e` that `gcd(e, modulus)` divides. -/
def Spec.targets (G : Spec) (e : ℕ) : List ℕ :=
  (List.range e).filter fun t => Nat.blt 0 t && Nat.beq (e % t) 0 && Nat.beq (t % Nat.gcd e G.modulus) 0

/-- A unit carries every nonzero target divisible by `gcd(e, modulus)` to a normalized one. -/
def Spec.normalizes (G : Spec) (e : ℕ) : Bool :=
  (List.range e).all fun b => Nat.beq b 0 || !Nat.beq (b % Nat.gcd e G.modulus) 0 ||
    (List.range e).any fun u => Nat.beq (Nat.gcd u e) 1 && (G.targets e).contains (u * b % e)

/-- A leaf of the search: the sevenfold sums reach the target or the support is listed. -/
def sevenLeaf (e b : ℕ) (cores : List (List ℕ)) (xs : List ℕ) : Bool :=
  (power e (0 :: xs) 7).contains b || cores.any (sameSet (0 :: xs))

/-- Every support of `j` residues containing zero whose sevenfold sums omit `b` is listed. -/
def sevenSearch (e b j : ℕ) (cores : List (List ℕ)) : Bool :=
  tripleSearch e b (sevenLeaf e b cores) (j - 1) 1 [] (initBits e b)

/-- The listed supports of one order and target. -/
def casesAt (cases : List (ℕ × ℕ × List ℕ × List Choice)) (e b : ℕ) :
    List (ℕ × ℕ × List ℕ × List Choice) :=
  cases.filter fun c => c.1 == e && c.2.1 == b

/-- Every normalized target is searched, and every listed support passes the width check. -/
def Spec.exactOK (G : Spec) (cases : List (ℕ × ℕ × List ℕ × List Choice)) (e j : ℕ) : Bool :=
  G.normalizes e && (G.targets e).all fun b =>
    sevenSearch e b j ((casesAt cases e b).map fun c => c.2.2.1) &&
      (casesAt cases e b).all fun c =>
        G.ordinary e j && supportScoreOK (G.gate e b j) c.2.2.1 c.2.2.2

/-- Every rank outside the exclusions is closed by enumeration or by the integrated bound, the
least scale is positive and the greatest scale is at most the cap. -/
def Spec.closed (G : Spec) (exact : List ℕ) (cases : List (ℕ × ℕ × List ℕ × List Choice)) : Bool :=
  Nat.blt 0 G.rateDen && Nat.blt G.rateDen (7 * G.rateNum) && NQ.le G.low G.cutoff &&
    NQ.lt (NQ.ofNat 0) G.low && NQ.le G.high G.cap &&
    G.ranks.all fun r => G.excluded.contains r.1 ||
      cond (exact.contains r.1) (G.exactOK cases r.1 r.2) (G.integralOK r.1 r.2)

end Erdos361.Certificates.T5bSevenfold
