module

public import Erdos361.Certificates.A15Powers.SixCoverage
public import Erdos361.Certificates.T5bSevenfold.Checker

/-!
# The moving sevenfold gate: removed-fiber tails

With deficit `δ = j - β e ≤ 1`, removing a fiber `θ` with the most holes from the input support
`Q` leaves `Q' = Q - {θ}`, and every pair with one label from `Q'` has occupancy at least
`P' = 2 - δ`. The word
`(h - p) Q + p Q'`, `1 ≤ p ≤ h/2`, then has tails from `h · cap`, shortened by `p P' low` when
`p (2P' - 2) ≥ 1`. A rank is closed by a listed search whose supports are scored per label from
ordinary or reduced words, for every choice of the removed label, or by the integrated bound of
the reduced words `(h - ⌊h/2⌋) Q + ⌊h/2⌋ Q'`, `2 ≤ h ≤ 7`. Their sizes are the projected Kneser
counts given by `deletedCount`. The bound credits the largest count among the tails reaching
each level, so it needs no nesting of the words.
-/

@[expose] public section

namespace Erdos361.Certificates.T5bSevenfold

open A15Powers T6TripledWidths

/-- The deficit `j - β e` is at most one. -/
def Spec.near (G : Spec) (e j : ℕ) : Bool :=
  Nat.ble (G.rateDen * j) (G.rateDen + G.rateNum * e)

/-- The occupancy `2 - (j - β e)` of a pair with a label outside the removed fiber. -/
def Spec.removedPair (G : Spec) (e j : ℕ) : NQ :=
  NQ.ofFrac (2 * G.rateDen + G.rateNum * e - G.rateDen * j) G.rateDen

/-- The height of a word with `p` labels from the reduced support: shortened by `p P' low` when
`p (2P' - 2) ≥ 1`. -/
def Spec.removedHeight (G : Spec) (e j h p : ℕ) : NQ :=
  if NQ.le (NQ.ofNat 1) (NQ.nsmul p (NQ.tsub (NQ.nsmul 2 (G.removedPair e j)) (NQ.ofNat 2))) then
    NQ.tsub (NQ.nsmul h G.cap) (NQ.nsmul p (NQ.mul (G.removedPair e j) G.low))
  else
    NQ.nsmul h G.cap

/-- The height of the word `(h - p) Q + p Q'`; `p = 0` is the ordinary word `hQ`. -/
def Spec.wordHeight (G : Spec) (e j h p : ℕ) : NQ :=
  cond (Nat.beq p 0) (height (G.gate e 0 j) h) (G.removedHeight e j h p)

/-- Trial division up to `d - 1`. -/
def primeB (d : ℕ) : Bool :=
  Nat.ble 2 d && (List.range' 2 (d - 2)).all fun i => !Nat.beq (d % i) 0

/-- The sevenfold sums of `j` labels fill every coset of a nontrivial subgroup of index `d`. -/
def deletedWide (e j d : ℕ) : Bool :=
  Nat.blt 1 (e / d) && Nat.blt e (7 * (j - 1) + 1 + e / d)

/-- The cosets met by `Q'` at a quotient of order `d`: at least `⌈(j - 1)/(e/d)⌉`. -/
def deletedShort (e j d : ℕ) : ℕ := (j + e / d - 2) / (e / d)

/-- The cosets met by `Q` at a quotient of order `d`: at least `⌈j/(e/d)⌉`, and one more than
`Q'` when the sevenfold sums fill the quotient. -/
def deletedFull (e j d : ℕ) : ℕ :=
  cond (deletedWide e j d) (Nat.max ((j + e / d - 1) / (e / d)) (deletedShort e j d + 1))
    ((j + e / d - 1) / (e / d))

/-- A prime quotient that Cauchy–Davenport fills with `4Q + 3Q'`. -/
def deletedSkip (e j d : ℕ) : Bool :=
  deletedWide e j d &&
    Nat.ble d (4 * (deletedFull e j d - 1) + 3 * (deletedShort e j d - 1) + 1) && primeB d

/-- The Kneser count of `(h - ⌊h/2⌋) Q + ⌊h/2⌋ Q'` with stabilizer of index `d`. -/
def deletedBound (e j h d : ℕ) : ℕ :=
  e / d * ((h - h / 2) * (deletedFull e j d - 1) + h / 2 * (deletedShort e j d - 1) + 1)

/-- The least Kneser count over the quotient orders `d ≥ 2` that are not skipped. -/
def deletedCount (e j h : ℕ) : ℕ :=
  ((List.range (e + 1)).filter fun d =>
      Nat.ble 2 d && Nat.beq (e % d) 0 && !deletedSkip e j d).foldr
    (fun d m => Nat.min (deletedBound e j h d) m) e

/-- The floor of the reduced tail `(h - ⌊h/2⌋) Q + ⌊h/2⌋ Q'`, clipped to `[low, cutoff]`. -/
def Spec.removedLevel (G : Spec) (e j h : ℕ) : NQ :=
  NQ.min G.cutoff (NQ.max G.low (NQ.tsub (NQ.ofNat 1) (G.removedHeight e j h (h / 2))))

/-- The credits of the reduced tails `h, ..., h + n - 1` from the running level `L` and the
running count `c`: each gap of the running minima of the levels times the largest count so far,
ending at the least scale. -/
def Spec.unionCredits (G : Spec) (e j : ℕ) : ℕ → ℕ → NQ → ℕ → NQ
  | _, 0, L, c => NQ.mul (NQ.tsub L G.low) (NQ.ofNat c)
  | h, n + 1, L, c =>
    NQ.add (NQ.mul (NQ.tsub L (NQ.min L (G.removedLevel e j h))) (NQ.ofNat c))
      (G.unionCredits e j (h + 1) n (NQ.min L (G.removedLevel e j h))
        (Nat.max c (deletedCount e j h)))

/-- The integrated bound with the reduced tails of `h = 2, ..., 7`:
`e (cutoff - low) ≤ bench · e + credits`. -/
def Spec.removedIntegralOK (G : Spec) (e j : ℕ) : Bool :=
  G.near e j && Nat.ble 2 j && NQ.le (NQ.mul (NQ.ofNat e) (NQ.tsub G.cutoff G.low))
    (NQ.add (NQ.mul G.bench (NQ.ofNat e)) (G.unionCredits e j 2 6 G.cutoff 0))

/-- A floor witness from the word `(h - p) Q + p Q'` (`p = 0` the ordinary word `hQ`, `h = 0`
the least scale) holding the complement of `m` copies of the label, and an arity `k` of a pure
hit of the target (zero for packing). -/
structure RChoice where
  /-- The length of the word. -/
  h : ℕ
  /-- The number of labels from the reduced support. -/
  p : ℕ
  /-- The number of copies of the label complemented by the word. -/
  m : ℕ
  /-- The arity used for the symmetric bound, or zero for packing. -/
  k : ℕ
  deriving Inhabited

/-- A listed support: order, normalized target, support, and groups of witnesses, each for a
removed label. A label outside the support stands for every label, with ordinary words only. -/
abbrev RCase := ℕ × ℕ × List ℕ × List (ℕ × List RChoice)

/-- The labels of the word `(h - p) Q + p Q'` with `Q' = Q - {thin}`. -/
def rWord (e : ℕ) (core : List ℕ) (thin h p : ℕ) : List ℕ :=
  cond (Nat.beq p 0) (power e core h)
    ((power e core (h - p)).flatMap fun x =>
      (power e (core.filter fun y => !Nat.beq y thin) p).map fun y => Nat.mod (Nat.add x y) e)

/-- The residue whose tail complements `m` copies of `r` at the target `b`. -/
def rComplement (e b m r : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add e b) (Nat.mod (Nat.mul m r) e)) e

/-- The floor selected by a witness. -/
def Spec.rFloor (G : Spec) (e j : ℕ) (c : RChoice) : NQ :=
  cond (Nat.beq c.h 0) G.low (NQ.divNat (NQ.tsub (NQ.ofNat 1) (G.wordHeight e j c.h c.p)) c.m)

/-- The width cap selected by a witness. -/
def Spec.rWidth (G : Spec) (e j : ℕ) (c : RChoice) : NQ :=
  cond (Nat.beq c.k 0) (NQ.tsub G.cutoff (G.rFloor e j c))
    (NQ.max (NQ.tsub G.cutoff (NQ.ofFrac 1 c.k)) (NQ.tsub (NQ.ofFrac 1 c.k) (G.rFloor e j c)))

/-- A witness is valid for the label `r`. -/
def Spec.rChoiceOK (G : Spec) (e b j : ℕ) (core : List ℕ) (thin r : ℕ) (c : RChoice) : Bool :=
  (Nat.beq c.h 0 ||
    (Nat.ble 2 c.h && Nat.ble c.h e && Nat.ble 1 c.m && Nat.ble c.m e &&
      cond (Nat.beq c.p 0) (G.ordinary e j) (Nat.ble (2 * c.p) c.h && core.contains thin) &&
      (rWord e core thin c.h c.p).contains (rComplement e b c.m r))) &&
  (Nat.beq c.k 0 || (Nat.ble 2 c.k && Nat.ble c.k e && Nat.beq (Nat.mod (Nat.mul c.k r) e) b))

/-- The sum of the selected width caps. -/
def Spec.rWidthSum (G : Spec) (e j : ℕ) : List RChoice → NQ
  | [] => NQ.ofNat 0
  | c :: cs => NQ.add (G.rWidth e j c) (G.rWidthSum e j cs)

/-- One witness per label, each valid, with total at most `bench · e`. -/
def Spec.rScoreOK (G : Spec) (e b j : ℕ) (core : List ℕ) (thin : ℕ) (cs : List RChoice) : Bool :=
  Nat.beq cs.length e &&
    ((List.range e).zip cs).all (fun (r, c) => G.rChoiceOK e b j core thin r c) &&
    NQ.le (G.rWidthSum e j cs) (NQ.mul G.bench (NQ.ofNat e))

/-- A leaf of the search: the sevenfold sums reach the target or the support is listed. -/
def sevenLeafMask (e b : ℕ) (cores : List (List ℕ)) (xs : List ℕ) : Bool :=
  Nat.testBit (powerMask e (0 :: xs) 7) b || cores.any (sameSet (0 :: xs))

/-- Every support of `j` residues containing zero whose sevenfold sums omit `b` is listed. -/
def sevenSearchMask (e b j : ℕ) (cores : List (List ℕ)) : Bool :=
  tripleSearch e b (sevenLeafMask e b cores) (j - 1) 1 [] (initBits e b)

/-- The listed supports of one order and target. -/
def rCasesAt (cases : List RCase) (e b : ℕ) : List RCase :=
  cases.filter fun c => c.1 == e && c.2.1 == b

/-- Every normalized target is searched, and every listed support has, for each removed label, a
group that passes the width check. -/
def Spec.removedExactOK (G : Spec) (cases : List RCase) (e j : ℕ) : Bool :=
  G.near e j && G.normalizes e && (G.targets e).all fun b =>
    sevenSearchMask e b j ((rCasesAt cases e b).map fun c => c.2.2.1) &&
      (rCasesAt cases e b).all fun c => c.2.2.1.all (fun x => Nat.blt x e) &&
        c.2.2.1.all fun θ => c.2.2.2.any fun g =>
          (Nat.beq g.1 θ || !c.2.2.1.contains g.1) && G.rScoreOK e b j c.2.2.1 g.1 g.2

/-- Every rank outside the exclusions is closed by enumeration, by the reduced integrated bound
or by the ordinary one; the least scale is positive and the greatest scale is at most the cap. -/
def Spec.closedRemoved (G : Spec) (exact removed : List ℕ) (cases : List RCase) : Bool :=
  Nat.blt 0 G.rateDen && Nat.blt G.rateDen (7 * G.rateNum) && NQ.le G.low G.cutoff &&
    NQ.lt (NQ.ofNat 0) G.low && NQ.le G.high G.cap &&
    G.ranks.all fun r => G.excluded.contains r.1 ||
      cond (exact.contains r.1) (G.removedExactOK cases r.1 r.2)
        (cond (removed.contains r.1) (G.removedIntegralOK r.1 r.2) (G.integralOK r.1 r.2))

end Erdos361.Certificates.T5bSevenfold
