module

public import Erdos361.Certificates.T4Generator.HighRate

/-! # Checker for the word splits of the row 19 ledger runs

A pair split branches on the word `h Z_i + k Z_j` of the windows of length `Y = g a` at
`t = v - i a` and `u = v - j a`. Either the word row `h Z_i + k Z_j ≤ g a (1 + (h + k - 2)/65)`
holds, or the word's stabilizer has an order `e < 65` with `e ∤ 420`, where the projected
supports `0 ∈ D ⊆ A` meet Kneser's bound `h (|A| - 1) + k (|D| - 1) ≤ e - 2 - f`, the closure
`J D ⊆ A` and the omission of the target class `b`. Then every window from index `i` on holds at
most `|A|/e` of its length, and every window from `j` on at most `|D|/e`.

A rank table for `(h, k, J)` lists pairs `(α, β)` that dominate every possible `(|A|/e, |D|/e)`.
`pairTableOK` checks it at every order `8 ≤ e < 65` with `e ∤ 420` and every proper divisor `b`
of `e` that is a multiple of `gcd 420 e`; a unit relabeling sends every target class to one of
these. At each rank `r` of `A` allowed by Kneser and the
unary test (`j u ≠ b` for `1 ≤ j ≤ h`), the largest rank of `D` allowed by Kneser, nesting and
the unary test up to `J h + k` is dominated, or a listed literal refutation `v` has `v - 1`
dominated and no supports of ranks `(r, v)` at all (`litRefuted`).

`pairSplitOK` recognizes a split of a cell: its word, its budget with the inward trim
of the cutoff `t`, the closure count `J`, the right side of its word row, and its rank options,
which must dominate the window caps of the pairs of a checked table, in order.

The three-input split has supports `D₂ ⊆ D₁ ⊆ A` with the
closures `J₀₁ D₁ ⊆ A`, `J₀₂ D₂ ⊆ A` and `J₁₂ D₂ ⊆ D₁`. `tripleTableOK` checks its rank table
the same way without literal refutations, and `tripleSplitOK` recognizes the split. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

open T4Exclusion (maskSum countMask)

/-! ### Rank tables -/

/-- The labels `u < e` none of whose first `m` multiples is the target class `b`. -/
def unaryCount (e b m : ℕ) : ℕ :=
  ((List.range e).filter fun u => (List.range' 1 m).all fun j => (j * u) % e != b).length

/-- Kneser's credit `e - 2 - f`, where `f` is the number of fixed points of the half-word
reflection when both multiplicities are even: `1` at odd `e` and `2` at even `e`. -/
def rankCredit (h k e : ℕ) : ℕ :=
  e - 2 - (if h % 2 == 0 && k % 2 == 0 then (if e % 2 == 1 then 1 else 2) else 0)

/-- Some pair of the table dominates the normalized ranks `(r/e, v/e)`. -/
def pairDominated (e r v : ℕ) (table : List (NQ × NQ)) : Bool :=
  table.any fun p => NQ.le ⟨r, e - 1⟩ p.1 && NQ.le ⟨v, e - 1⟩ p.2

/-- The completions of the mask `a` by `left` new labels, increasing from `next`, whose `h`-fold
sumset plus the mask `kd` misses `b`: `true` when there is none. -/
def litExtend (e b h kd : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | left + 1, next, a =>
    (List.range' next (e - next)).all fun x =>
      a.testBit x || (maskSum e (maskNsmul e (a ||| 2 ^ x) h) kd).testBit b ||
        litExtend e b h kd left (x + 1) (a ||| 2 ^ x)

/-- A short support with closure mask `m` and `k`-fold mask `kd` is pruned: `J D` has more than
`r` labels, or `h (J D) + k D` contains `b`. -/
def litPrune (e b h r m kd : ℕ) : Bool :=
  Nat.blt r (countMask e m) || (maskSum e (maskNsmul e m h) kd).testBit b

/-- The completions of the short mask `d ∋ 0` by `left` labels, increasing from `next`: `true`
when none has a long support `A ⊇ J D` of `r` labels with `b ∉ h A + k D`. -/
def litShort (e b h k J r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, d =>
    litPrune e b h r (maskNsmul e d J) (maskNsmul e d k) ||
      litExtend e b h (maskNsmul e d k) (r - countMask e (maskNsmul e d J)) 1 (maskNsmul e d J)
  | left + 1, next, d =>
    litPrune e b h r (maskNsmul e d J) (maskNsmul e d k) ||
      (List.range' next (e - next)).all fun x => litShort e b h k J r left (x + 1) (d ||| 2 ^ x)

/-- No supports `0 ∈ D ⊆ A` modulo `e` have `|D| = v`, `|A| = r`, `J D ⊆ A` and
`b ∉ h A + k D`. -/
def litRefuted (e b h k J r v : ℕ) : Bool := litShort e b h k J r (v - 1) 1 1

/-- A literal refutation `(e, b, r, v)` of a rank table. -/
structure LitRef where
  /-- The order. -/
  e : ℕ
  /-- The target class. -/
  b : ℕ
  /-- The rank of the long support. -/
  r : ℕ
  /-- The least refuted rank of the short support. -/
  v : ℕ

/-- One rank `r` of the long support at the order `e` and the target class `b`, where `cs` is
the unary count of the short support: the largest short rank that Kneser, nesting and the
unary test allow is dominated, or a listed refutation `v` has `v - 1` dominated and refutes
`(r, v)`. -/
def pairRankOK (h k J e b cs : ℕ) (table : List (NQ × NQ)) (refs : List LitRef) (r : ℕ) :
    Bool :=
  pairDominated e r (min r (min cs (1 + (rankCredit h k e - h * (r - 1)) / k))) table ||
    refs.any fun x => x.e == e && x.b == b && x.r == r &&
      (x.v == 1 || pairDominated e r (x.v - 1) table) && litRefuted e b h k J r x.v

/-- Every rank of the long support allowed by Kneser and the unary test passes `pairRankOK`. -/
def pairTargetOK (h k J e b : ℕ) (table : List (NQ × NQ)) (refs : List LitRef) : Bool :=
  (List.range' 1 (min (unaryCount e b h) (1 + rankCredit h k e / h))).all
    (pairRankOK h k J e b (unaryCount e b (J * h + k)) table refs)

/-- An order `e` divides `420`, or every proper divisor `b` of `e` that is a multiple of
`gcd 420 e` passes `pairTargetOK`. -/
def pairOrderOK (h k J : ℕ) (table : List (NQ × NQ)) (refs : List LitRef) (e : ℕ) : Bool :=
  420 % e == 0 || (List.range e).all fun b =>
    b == 0 || e % b != 0 || b % Nat.gcd 420 e != 0 || pairTargetOK h k J e b table refs

/-- A rank table of the pair splits with multiplicities `(h, k)` and closure count `J`. -/
structure PairTable where
  /-- The multiplicity of the longer input. -/
  h : ℕ
  /-- The multiplicity of the shorter input. -/
  k : ℕ
  /-- The closure count. -/
  J : ℕ
  /-- The dominating pairs `(α, β)`, in the order of the split options. -/
  table : List (NQ × NQ)
  /-- The literal refutations. -/
  refs : List LitRef

/-- A rank table passes at every order `8 ≤ e < 65`. -/
def pairTableOK (t : PairTable) : Bool :=
  Nat.ble 1 t.h && Nat.ble 1 t.k && Nat.ble 1 t.J &&
    (List.range' 8 57).all (pairOrderOK t.h t.k t.J t.table t.refs)

/-! ### Splits -/

/-- The word with `h` on the `g` windows from `i` and `k` on the `g` windows from `j`. -/
def makeWord (size i j g h k : ℕ) : List ℕ :=
  (List.range size).map fun q =>
    (if Nat.ble i q && Nat.blt q (i + g) then h else 0) +
      (if Nat.ble j q && Nat.blt q (j + g) then k else 0)

/-- The width `min (u, v - (q + 1) l)₊` of the window `q` in the cell `[l, u]`. -/
def splitWidth (cutoff lo hi : NQ) (q : ℕ) : NQ :=
  NQ.min hi (NQ.tsub cutoff (NQ.nsmul (q + 1) lo))

/-- The cap of the window `q` in the rank option of the pair `p = (α, β)`: the width before
`i`, the trimmed width at `i`, `α` of the width before `j` and `β` of it from `j` on. -/
def pairOptionCap (cutoff lo hi trim : NQ) (i j : ℕ) (p : NQ × NQ) (q : ℕ) : NQ :=
  if Nat.blt q i then splitWidth cutoff lo hi q
  else if q == i then
    NQ.add (NQ.mul (splitWidth cutoff lo hi q) p.1) (NQ.mul trim (NQ.tsub (NQ.ofNat 1) p.1))
  else if Nat.blt q j then NQ.mul (splitWidth cutoff lo hi q) p.1
  else NQ.mul (splitWidth cutoff lo hi q) p.2

/-- Every entry of the caps from the window `q` on is at least the value of `f` there. -/
def capsCover (f : ℕ → NQ) : ℕ → List NQ → Bool
  | _, [] => true
  | q, c :: cs => NQ.le (f q) c && capsCover f (q + 1) cs

/-- The options cover the pairs of the table in order: each option's caps are at least the
caps of its pair. -/
def optionsCover (f : NQ × NQ → ℕ → NQ) : List (NQ × NQ) → Branches → Bool
  | [], _ => true
  | p :: ps, .cons caps _ rest => capsCover (f p) 0 caps && optionsCover f ps rest
  | _ :: _, .nil => false

/-- The inward trim `((h t + k u - 1 - g l)/h)₊` of the cutoff `t = v - i l`. -/
def pairTrim (cutoff lo : NQ) (i j g h k : ℕ) : NQ :=
  NQ.divNat (NQ.tsub (NQ.add (NQ.nsmul h (NQ.tsub cutoff (NQ.nsmul i lo)))
    (NQ.nsmul k (NQ.tsub cutoff (NQ.nsmul j lo)))) (NQ.add (NQ.ofNat 1) (NQ.nsmul g lo))) h

/-- The closure count `max 1 ⌊(v - i u - trim)/(v - j l)⌋`. -/
def pairReps (cutoff lo hi trim : NQ) (i j : ℕ) : ℕ :=
  Nat.max 1 (NQ.floorNat (NQ.div (NQ.tsub (NQ.tsub cutoff (NQ.nsmul i hi)) trim)
    (NQ.tsub cutoff (NQ.nsmul j lo))))

/-- The word row's least right side `g u (1 + (h + k - 2)/65) + h trim`. -/
def pairWordBound (hi trim : NQ) (g h k : ℕ) : NQ :=
  NQ.add (NQ.mul (NQ.nsmul g hi) ⟨63 + h + k, 64⟩) (NQ.nsmul h trim)

/-- The split's closure count `J` is one or has `J (v - j l) ≤ v - i u - trim`, and a table for
`(h, k, J)` has its options covering its pairs. -/
def pairSplitReps (tables : List PairTable) (cutoff lo hi trim : NQ) (options : Branches)
    (i j h k J : ℕ) : Bool :=
  (J == 1 || NQ.le (NQ.nsmul J (NQ.tsub cutoff (NQ.nsmul j lo)))
    (NQ.tsub (NQ.tsub cutoff (NQ.nsmul i hi)) trim)) &&
  tables.any fun t => t.h == h && t.k == k && t.J == J &&
    optionsCover (pairOptionCap cutoff lo hi trim i j) t.table options

/-- The split's budget `h (v - i l - trim) + k (v - j l) ≤ 1 + g l` holds with a trim of at most
a third of `l`, below the width of the window `i` and below `v - i u`, and its right side is at
least `pairWordBound`. -/
def pairSplitTrim (tables : List PairTable) (cutoff lo hi : NQ) (rhs : NQ) (options : Branches)
    (i j g h k : ℕ) (trim : NQ) : Bool :=
  NQ.le (NQ.add (NQ.nsmul h (NQ.tsub (NQ.tsub cutoff (NQ.nsmul i lo)) trim))
    (NQ.nsmul k (NQ.tsub cutoff (NQ.nsmul j lo)))) (NQ.add (NQ.ofNat 1) (NQ.nsmul g lo)) &&
  NQ.le (NQ.nsmul 3 trim) lo && NQ.le trim (splitWidth cutoff lo hi i) &&
  NQ.le trim (NQ.tsub cutoff (NQ.nsmul i hi)) && NQ.le (pairWordBound hi trim g h k) rhs &&
  pairSplitReps tables cutoff lo hi trim options i j h k (pairReps cutoff lo hi trim i j)

/-- The split is the pair word with `h` copies of the `g` windows from `i` and `k` copies of the
`g` windows from `j`, and it passes `pairSplitTrim` at the trim given by `pairTrim`. -/
def pairSplitWith (tables : List PairTable) (cutoff lo hi : NQ) (size : ℕ) (word : List ℕ)
    (rhs : NQ) (options : Branches) (i j g h k : ℕ) : Bool :=
  word == makeWord size i j g h k && Nat.ble 1 g && Nat.ble 1 h && Nat.ble 1 k && Nat.blt i j &&
    NQ.le (NQ.nsmul j hi) cutoff &&
    pairSplitTrim tables cutoff lo hi rhs options i j g h k (pairTrim cutoff lo i j g h k)

/-- The index of the first nonzero entry. -/
def firstNonzero : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x == 0 then firstNonzero xs + 1 else 0

/-- The split is a pair split: its first window `i` and multiplicity `h` are read off the word,
and some length `g ≤ 4` and later window `j` pass `pairSplitWith`. -/
def pairSplitOK (tables : List PairTable) (cutoff lo hi : NQ) (size : ℕ) (word : List ℕ)
    (rhs : NQ) (options : Branches) : Bool :=
  (List.range' 1 4).any fun g => (List.range' (firstNonzero word + 1) (size - (firstNonzero word + 1))).any fun j =>
    pairSplitWith tables cutoff lo hi size word rhs options (firstNonzero word) j g
      (word.getD (firstNonzero word) 0)
      (word.getD j 0 - if Nat.blt j (firstNonzero word + g) then word.getD (firstNonzero word) 0
        else 0)

/-! ### Three-input splits -/

/-- A three-input split with its rank table: the windows of length `g a` from `i₀ < i₁ < i₂`
with multiplicities `h₀, h₁, h₂`, the closure counts `J₀₁, J₀₂, J₁₂`, and the dominating
triples `(α, β, γ)` in the order of the split options. -/
structure TripleTable where
  /-- The window count of each input. -/
  g : ℕ
  /-- The first window of the longest input. -/
  i₀ : ℕ
  /-- The first window of the middle input. -/
  i₁ : ℕ
  /-- The first window of the shortest input. -/
  i₂ : ℕ
  /-- The multiplicity of the longest input. -/
  h₀ : ℕ
  /-- The multiplicity of the middle input. -/
  h₁ : ℕ
  /-- The multiplicity of the shortest input. -/
  h₂ : ℕ
  /-- The closure count of the middle input in the longest. -/
  J₀₁ : ℕ
  /-- The closure count of the shortest input in the longest. -/
  J₀₂ : ℕ
  /-- The closure count of the shortest input in the middle. -/
  J₁₂ : ℕ
  /-- The dominating triples. -/
  table : List (NQ × NQ × NQ)

/-- Kneser's credit `e - 2 - f` of a three-input word, where `f` counts the fixed points of the
half-word reflection when all three multiplicities are even. -/
def tripleCredit (t : TripleTable) (e : ℕ) : ℕ :=
  e - 2 - (if t.h₀ % 2 == 0 && t.h₁ % 2 == 0 && t.h₂ % 2 == 0 then
    (if e % 2 == 1 then 1 else 2) else 0)

/-- Some triple of the table dominates the normalized ranks `(r/e, v/e, w/e)`. -/
def tripleDominated (e r v w : ℕ) (table : List (NQ × NQ × NQ)) : Bool :=
  table.any fun p => NQ.le ⟨r, e - 1⟩ p.1 && NQ.le ⟨v, e - 1⟩ p.2.1 && NQ.le ⟨w, e - 1⟩ p.2.2

/-- One rank `r` of the longest support at the order `e`, where `c₁` and `c₂` are the unary
counts of the middle and shortest supports: at every middle rank `v` that Kneser, nesting and
the unary test allow, the largest allowed shortest rank is dominated. -/
def tripleRankOK (t : TripleTable) (e c₁ c₂ r : ℕ) : Bool :=
  (List.range' 1 (min r (min c₁ (1 + (tripleCredit t e - t.h₀ * (r - 1)) / t.h₁)))).all fun v =>
    tripleDominated e r v (min v (min c₂
      (1 + (tripleCredit t e - t.h₀ * (r - 1) - t.h₁ * (v - 1)) / t.h₂))) t.table

/-- Every rank of the longest support allowed by Kneser and the unary test passes
`tripleRankOK` at the target class `b`. -/
def tripleTargetOK (t : TripleTable) (e b : ℕ) : Bool :=
  (List.range' 1 (min (unaryCount e b t.h₀) (1 + tripleCredit t e / t.h₀))).all
    (tripleRankOK t e (unaryCount e b (t.h₀ * t.J₀₁ + t.h₁))
      (unaryCount e b (t.h₀ * t.J₀₂ + t.h₁ * t.J₁₂ + t.h₂)))

/-- An order `e` divides `420`, or every proper divisor `b` of `e` that is a multiple of
`gcd 420 e` passes `tripleTargetOK`. -/
def tripleOrderOK (t : TripleTable) (e : ℕ) : Bool :=
  420 % e == 0 || (List.range e).all fun b =>
    b == 0 || e % b != 0 || b % Nat.gcd 420 e != 0 || tripleTargetOK t e b

/-- A three-input rank table passes at every order `8 ≤ e < 65`. -/
def tripleTableOK (t : TripleTable) : Bool :=
  Nat.ble 1 t.g && Nat.ble 1 t.h₀ && Nat.ble 1 t.h₁ && Nat.ble 1 t.h₂ && Nat.ble 1 t.J₀₁ &&
    Nat.ble 1 t.J₀₂ && Nat.ble 1 t.J₁₂ && (List.range' 8 57).all (tripleOrderOK t)

/-- The word with `h₀, h₁, h₂` on the `g` windows from `i₀, i₁, i₂`. -/
def makeTripleWord (size : ℕ) (t : TripleTable) : List ℕ :=
  (List.range size).map fun q =>
    (if Nat.ble t.i₀ q && Nat.blt q (t.i₀ + t.g) then t.h₀ else 0) +
      (if Nat.ble t.i₁ q && Nat.blt q (t.i₁ + t.g) then t.h₁ else 0) +
        (if Nat.ble t.i₂ q && Nat.blt q (t.i₂ + t.g) then t.h₂ else 0)

/-- The cap of the window `q` in the rank option of the triple `p = (α, β, γ)`: the width before
`i₀`, then `α`, `β` and `γ` of it from `i₀`, `i₁` and `i₂` on. -/
def tripleOptionCap (cutoff lo hi : NQ) (t : TripleTable) (p : NQ × NQ × NQ) (q : ℕ) : NQ :=
  if Nat.blt q t.i₀ then splitWidth cutoff lo hi q
  else if Nat.blt q t.i₁ then NQ.mul (splitWidth cutoff lo hi q) p.1
  else if Nat.blt q t.i₂ then NQ.mul (splitWidth cutoff lo hi q) p.2.1
  else NQ.mul (splitWidth cutoff lo hi q) p.2.2

/-- The closure count `J` of the cutoff `v - j l` in the cutoff `v - i u` is one, or `J` copies of
the shorter fit: `J (v - j l) ≤ v - i u`. -/
def closureOK (cutoff lo hi : NQ) (i j J : ℕ) : Bool :=
  J == 1 || NQ.le (NQ.nsmul J (NQ.tsub cutoff (NQ.nsmul j lo))) (NQ.tsub cutoff (NQ.nsmul i hi))

/-- The options cover the triples of the table in order. -/
def tripleOptionsCover (f : NQ × NQ × NQ → ℕ → NQ) : List (NQ × NQ × NQ) → Branches → Bool
  | [], _ => true
  | p :: ps, .cons caps _ rest => capsCover (f p) 0 caps && tripleOptionsCover f ps rest
  | _ :: _, .nil => false

/-- The split is the three-input word of a listed table, within the budget
`h₀ (v - i₀ l) + h₁ (v - i₁ l) + h₂ (v - i₂ l) ≤ 1 + g l`, with right side at least
`g u (1 + (h₀ + h₁ + h₂ - 2)/65)`, checked closure counts, and options covering the table's
triples. -/
def tripleSplitOK (tables : List TripleTable) (cutoff lo hi : NQ) (size : ℕ) (word : List ℕ)
    (rhs : NQ) (options : Branches) : Bool :=
  tables.any fun t =>
    word == makeTripleWord size t && Nat.blt t.i₀ t.i₁ && Nat.blt t.i₁ t.i₂ &&
      NQ.le (NQ.nsmul t.i₂ hi) cutoff &&
      NQ.le (NQ.add (NQ.add (NQ.nsmul t.h₀ (NQ.tsub cutoff (NQ.nsmul t.i₀ lo)))
        (NQ.nsmul t.h₁ (NQ.tsub cutoff (NQ.nsmul t.i₁ lo))))
          (NQ.nsmul t.h₂ (NQ.tsub cutoff (NQ.nsmul t.i₂ lo))))
        (NQ.add (NQ.ofNat 1) (NQ.nsmul t.g lo)) &&
      NQ.le (NQ.mul (NQ.nsmul t.g hi) ⟨63 + t.h₀ + t.h₁ + t.h₂, 64⟩) rhs &&
      closureOK cutoff lo hi t.i₀ t.i₁ t.J₀₁ && closureOK cutoff lo hi t.i₀ t.i₂ t.J₀₂ &&
      closureOK cutoff lo hi t.i₁ t.i₂ t.J₁₂ &&
      tripleOptionsCover (tripleOptionCap cutoff lo hi t) t.table options

/-! ### Trees -/

mutual
  /-- Every split of a tree passes `ok`. -/
  def treeSplitsOK (ok : List ℕ → NQ → Branches → Bool) : Tree → Bool
    | .leaf _ => true
    | .receiver _ => true
    | .split word rhs child options =>
      ok word rhs options && treeSplitsOK ok child && branchSplitsOK ok options
  /-- Every split of the option branches passes `ok`. -/
  def branchSplitsOK (ok : List ℕ → NQ → Branches → Bool) : Branches → Bool
    | .nil => true
    | .cons _ child rest => treeSplitsOK ok child && branchSplitsOK ok rest
end

/-- Every split of the cell's tree is a pair split of the pair tables or a three-input split of
the triple tables. -/
def cellSplitsOK (pairs : List PairTable) (triples : List TripleTable) (cutoff : NQ) (c : Cell) :
    Bool :=
  treeSplitsOK (fun word rhs options =>
    pairSplitOK pairs cutoff c.lo c.hi c.size word rhs options ||
      tripleSplitOK triples cutoff c.lo c.hi c.size word rhs options) c.tree

/-- Every split of every cell of the range passes `cellSplitsOK`. -/
def runSplitsOK (pairs : List PairTable) (triples : List TripleTable) (r : Run) : Bool :=
  r.cells.all (cellSplitsOK pairs triples r.cutoff)

end Erdos361.Certificates.T4Generator
