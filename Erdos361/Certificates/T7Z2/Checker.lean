module

public import Erdos361.Certificates.T7Donors.Checker

/-! # Case-B checker for the bottom donor at 23/60

On the two bands `[4/45, 4267/48000]` and `[12803/144000, 179/2000]` of anchor A2 the least scale
`a` has `4a < 23/60 < 5a`, so `P(23/60) = X_0 + X_1 + X_2 + p` with `X_i = Z(23/60 - i a)` and `p`
the mass of the bottom donor below `c = 23/60 - 3a`.
In case B, `p > π(a) = -217/1000 + 5a/2`, the donor has a Lev type `(d, k)` with
`d k p ≤ w ≤ d (k + 1) p` and `w ≤ c - a`, and a residue whose `gcd` with `d` is `g`.

A point `(a, p, w)` lies under one Lev threshold `t`: of the arities `h ≥ 2k` up to `hmax` with
`d ∣ h g`, the first `t` blocks end below the target (`1 - Z_h ≥ 0`) and the rest start above it
(`A_h - 1 ≥ 0`), with `A_h = h a + 2 k w - k (k + 1) d p` and `Z_h = h a + (h - 2k) w +
k (k + 1) d p`. Each threshold has a tree of cuts whose leaves are empty or bound
`p + X_0 + X_1 + X_2` by `1/12` with rows:

- `tri`: an unsaturated triple `X_i + X_j + X_k ≤ a` within the budget `t_i + t_j + t_k ≤ 1 + a`,
  with `t_i = 23/60 - i a` and `X_3 = p`;
- `pair`: the pair cap `X_i + X_j ≤ a/2 + (t_i + t_j - (1 + a)/2)₊` on one side of its kink;
- `shadow`: the shadow lemma on the window `(t_{i+1}, t_i]`, class by class. Each
  class `c` modulo `d`, labelled relative to `g`, cuts the window into groups that cost their
  length, nothing when a reflected Lev block forbids them, or the deficit `δ_h` of a reflected
  layer they are charged to.

Every affine inequality on a leaf is a Farkas certificate: multipliers on the constraints in force
whose combination leaves a nonnegative constant. -/

@[expose] public section

namespace Erdos361.Certificates.T7Z2

open T7Donors (Lin residual isZero positive)

/-- The sum of two forms. -/
def Lin.add (f g : Lin) : Lin :=
  ⟨SQ.add f.c₀ g.c₀, SQ.add f.ca g.ca, SQ.add f.cp g.cp, SQ.add f.cw g.cw⟩

/-- The difference of two forms. -/
def Lin.sub (f g : Lin) : Lin :=
  ⟨SQ.sub f.c₀ g.c₀, SQ.sub f.ca g.ca, SQ.sub f.cp g.cp, SQ.sub f.cw g.cw⟩

/-- A nonnegative multiple of a form. -/
def Lin.smul (q : NQ) (f : Lin) : Lin :=
  ⟨SQ.mul (SQ.ofNQ q) f.c₀, SQ.mul (SQ.ofNQ q) f.ca, SQ.mul (SQ.ofNQ q) f.cp,
    SQ.mul (SQ.ofNQ q) f.cw⟩

/-- A form divided by a natural number. -/
def Lin.divNat (f : Lin) (k : ℕ) : Lin :=
  ⟨SQ.divNat f.c₀ k, SQ.divNat f.ca k, SQ.divNat f.cp k, SQ.divNat f.cw k⟩

/-- The form is a nonnegative constant. -/
def Lin.nonnegConst : Lin → Bool
  | ⟨c₀, ca, cp, cw⟩ => isZero ca && isZero cp && isZero cw && SQ.le (SQ.ofNat 0) c₀

/-- The combination of the constraints leaves a nonnegative constant of `f`. -/
def nonneg (cs : List Lin) (lam : List (ℕ × NQ)) (f : Lin) : Bool :=
  Lin.nonnegConst (residual cs f lam)

/-- The cutoff `t_i = 23/60 - i a` of the window `i`. -/
def top (i : ℕ) : Lin := ⟨SQ.ofNQ ⟨23, 59⟩, SQ.negate (SQ.ofNat i), SQ.ofNat 0, SQ.ofNat 0⟩

/-- The bottom `(1 - h (a + w)) / k` of the reflected layer of the block `h`. -/
def endB (k h : ℕ) : Lin :=
  Lin.divNat ⟨SQ.ofNat 1, SQ.negate (SQ.ofNat h), SQ.ofNat 0, SQ.negate (SQ.ofNat h)⟩ k

/-- The top `(1 - h a) / k` of the reflected layer of the block `h`. -/
def endT (k h : ℕ) : Lin :=
  Lin.divNat ⟨SQ.ofNat 1, SQ.negate (SQ.ofNat h), SQ.ofNat 0, SQ.ofNat 0⟩ k

/-- The top `(1 - A_h) / k` of the reflected filled block. -/
def endZ (d κ k h : ℕ) : Lin :=
  Lin.divNat ⟨SQ.ofNat 1, SQ.negate (SQ.ofNat h), SQ.ofNat (κ * (κ + 1) * d),
    SQ.negate (SQ.ofNat (2 * κ))⟩ k

/-- The bottom `(1 - Z_h) / k` of the reflected filled block. -/
def endY (d κ k h : ℕ) : Lin :=
  Lin.divNat ⟨SQ.ofNat 1, SQ.negate (SQ.ofNat h), SQ.negate (SQ.ofNat (κ * (κ + 1) * d)),
    SQ.sub (SQ.ofNat (2 * κ)) (SQ.ofNat h)⟩ k

/-- The deficit `δ_h = m w - m (m + 1) d p / 2` of the `h`-fold layer, `m = min(h, κ)`. -/
def deficit (d κ h : ℕ) : Lin :=
  ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.negate (SQ.ofNat (min h κ * (min h κ + 1) / 2 * d)),
    SQ.ofNat (min h κ)⟩

/-- `A_h - 1`: the block `h` starts above the target. -/
def aSubOne (d κ h : ℕ) : Lin :=
  ⟨SQ.negate (SQ.ofNat 1), SQ.ofNat h, SQ.negate (SQ.ofNat (κ * (κ + 1) * d)), SQ.ofNat (2 * κ)⟩

/-- `1 - Z_h`: the block `h` ends below the target. -/
def oneSubZ (d κ h : ℕ) : Lin :=
  ⟨SQ.ofNat 1, SQ.negate (SQ.ofNat h), SQ.negate (SQ.ofNat (κ * (κ + 1) * d)),
    SQ.sub (SQ.ofNat (2 * κ)) (SQ.ofNat h)⟩

/-- The cap `π(a) = -217/1000 + 5a/2` of case A. -/
def capPi : Lin := ⟨SQ.negate (SQ.ofNQ ⟨217, 999⟩), SQ.ofNQ ⟨5, 1⟩, SQ.ofNat 0, SQ.ofNat 0⟩

/-- The constraints of the type `(d, κ)` on `[lo, hi]`: `a - lo`, `hi - a`, `p - π(a)`,
`w - d κ p`, `d (κ + 1) p - w` and `23/60 - 4a - w`. -/
def base (lo hi : NQ) (d κ : ℕ) : List Lin :=
  [⟨SQ.negate (SQ.ofNQ lo), SQ.ofNat 1, SQ.ofNat 0, SQ.ofNat 0⟩,
    ⟨SQ.ofNQ hi, SQ.negate (SQ.ofNat 1), SQ.ofNat 0, SQ.ofNat 0⟩,
    Lin.sub ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat 1, SQ.ofNat 0⟩ capPi,
    ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.negate (SQ.ofNat (d * κ)), SQ.ofNat 1⟩,
    ⟨SQ.ofNat 0, SQ.ofNat 0, SQ.ofNat (d * (κ + 1)), SQ.negate (SQ.ofNat 1)⟩,
    ⟨SQ.ofNQ ⟨23, 59⟩, SQ.negate (SQ.ofNat 4), SQ.ofNat 0, SQ.negate (SQ.ofNat 1)⟩]

/-- The arities `2κ ≤ h ≤ hmax` with `d ∣ h g`. -/
def arities (d κ g hmax : ℕ) : List ℕ :=
  (List.range' (2 * κ) (hmax + 1 - 2 * κ)).filter fun h => Nat.beq (h * g % d) 0

/-- The constraints of the threshold `t`: the first `t` blocks end below the target, the rest
start above it. -/
def thresholds (d κ : ℕ) (hs : List ℕ) (t : ℕ) : List Lin :=
  (hs.take t).map (oneSubZ d κ) ++ (hs.drop t).map (aSubOne d κ)

/-- An end of a group: an end of a reflected layer or block of `(k, h)`. -/
inductive Pt where
  /-- `(1 - h (a + w)) / k`. -/
  | b (k h : ℕ)
  /-- `(1 - h a) / k`. -/
  | t (k h : ℕ)
  /-- `(1 - A_h) / k`. -/
  | z (k h : ℕ)
  /-- `(1 - Z_h) / k`. -/
  | y (k h : ℕ)

/-- The form of an end. -/
def Pt.form (d κ : ℕ) : Pt → Lin
  | .b k h => endB k h
  | .t k h => endT k h
  | .z k h => endZ d κ k h
  | .y k h => endY d κ k h

/-- The status of a group, with its certificates. -/
inductive Status where
  /-- The group costs its length. -/
  | len (lam : List (ℕ × NQ))
  /-- The reflected block `(k, h)` forbids the group. -/
  | forb (k h : ℕ) (lamLo lamHi : List (ℕ × NQ))
  /-- The group lies in the reflected layer `(k, h)` and costs its deficit. -/
  | charge (k h : ℕ) (lamLo lamHi : List (ℕ × NQ))

/-- The class `c` (relative to `g`) reflects into the class of the target through `(k, h)`:
`k ≥ 1` and `k c + h g ≡ 0` modulo `d`. -/
def admissible (d g c k h : ℕ) : Bool :=
  Nat.ble 1 k && Nat.beq ((k * c + h * g) % d) 0

/-- A group from `lo` to `hi` has its status. -/
def Status.ok (d κ g c : ℕ) (cs : List Lin) (lo hi : Lin) : Status → Bool
  | .len lam => nonneg cs lam (Lin.sub hi lo)
  | .forb k h lamLo lamHi => admissible d g c k h && Nat.ble (2 * κ) h &&
      nonneg cs lamLo (Lin.sub lo (endY d κ k h)) && nonneg cs lamHi (Lin.sub (endZ d κ k h) hi)
  | .charge k h lamLo lamHi => admissible d g c k h && Nat.ble 1 h &&
      nonneg cs lamLo (Lin.sub lo (endB k h)) && nonneg cs lamHi (Lin.sub (endT k h) hi)

/-- The cost of a group from `lo` to `hi`. -/
def Status.cost (d κ : ℕ) (lo hi : Lin) : Status → Lin
  | .len _ => Lin.sub hi lo
  | .forb .. => Lin.zero
  | .charge _ h _ _ => deficit d κ h

/-- The groups of a class from `lo` to `v`: each with its status and upper end, then the last. -/
def chainOK (d κ g c : ℕ) (cs : List Lin) (v : Lin) : Lin → List (Status × Pt) → Status → Bool
  | lo, [], last => last.ok d κ g c cs lo v
  | lo, (st, e) :: rest, last =>
      st.ok d κ g c cs lo (e.form d κ) && chainOK d κ g c cs v (e.form d κ) rest last

/-- The cost of the groups of a class. -/
def chainCost (d κ : ℕ) (v : Lin) : Lin → List (Status × Pt) → Status → Lin
  | lo, [], last => last.cost d κ lo v
  | lo, (st, e) :: rest, last =>
      Lin.add (st.cost d κ lo (e.form d κ)) (chainCost d κ v (e.form d κ) rest last)

/-- The classes `c, c + 1, …` of the window `i` pass, and they are `d` in all. -/
def classesOK (d κ g i : ℕ) (cs : List Lin) : ℕ → List (List (Status × Pt) × Status) → Bool
  | c, [] => Nat.beq c d
  | c, r :: rest =>
      chainOK d κ g c cs (top i) (top (i + 1)) r.1 r.2 && classesOK d κ g i cs (c + 1) rest

/-- The summed cost of the classes of the window `i`. -/
def classesCost (d κ i : ℕ) : List (List (Status × Pt) × Status) → Lin
  | [] => Lin.zero
  | r :: rest => Lin.add (chainCost d κ (top i) (top (i + 1)) r.1 r.2) (classesCost d κ i rest)

/-- A row of an LP leaf. -/
inductive Row where
  /-- `X_i + X_j + X_k ≤ a` within the budget. -/
  | tri (i j k : ℕ) (lam : List (ℕ × NQ))
  /-- `X_i + X_j ≤ a/2 + E` with `E = t_i + t_j - (1 + a)/2 ≥ 0` (`pos`), or `≤ a/2` with
  `E ≤ 0`. -/
  | pair (i j : ℕ) (pos : Bool) (lam : List (ℕ × NQ))
  /-- `X_i ≤ σ_i / d`, the shadow of the classes. -/
  | shadow (i : ℕ) (classes : List (List (Status × Pt) × Status))

/-- `1` when `i = m`. -/
def ind (i m : ℕ) : ℕ := cond (Nat.beq i m) 1 0

/-- The coefficient of `X_m`, `m < 3`, in a row. -/
def Row.coef (m : ℕ) : Row → ℕ
  | .tri i j k _ => ind i m + ind j m + ind k m
  | .pair i j _ _ => ind i m + ind j m
  | .shadow i _ => ind i m

/-- The excess `E = t_i + t_j - (1 + a)/2` of a pair. -/
def pairExcess (i j : ℕ) : Lin :=
  Lin.sub (Lin.add (top i) (top j)) ⟨SQ.ofNQ ⟨1, 1⟩, SQ.ofNQ ⟨1, 1⟩, SQ.ofNat 0, SQ.ofNat 0⟩

/-- The bound of a row, with the terms `X_3 = p` moved to it. -/
def Row.bound (d κ : ℕ) : Row → Lin
  | .tri i j k _ => ⟨SQ.ofNat 0, SQ.ofNat 1, SQ.negate (SQ.ofNat (ind i 3 + ind j 3 + ind k 3)),
      SQ.ofNat 0⟩
  | .pair i j pos _ => Lin.add ⟨SQ.ofNat 0, SQ.ofNQ ⟨1, 1⟩,
      SQ.negate (SQ.ofNat (ind i 3 + ind j 3)), SQ.ofNat 0⟩ (cond pos (pairExcess i j) Lin.zero)
  | .shadow i classes => Lin.divNat (classesCost d κ i classes) d

/-- A row passes. -/
def Row.ok (d κ g : ℕ) (cs : List Lin) : Row → Bool
  | .tri i j k lam => Nat.ble i 3 && Nat.ble j 3 && Nat.ble k 3 && Nat.ble 1 (i + j + k) &&
      nonneg cs lam (Lin.sub ⟨SQ.ofNat 1, SQ.ofNat 1, SQ.ofNat 0, SQ.ofNat 0⟩
        (Lin.add (Lin.add (top i) (top j)) (top k)))
  | .pair i j pos lam => Nat.ble i 3 && Nat.ble j 3 &&
      nonneg cs lam (cond pos (pairExcess i j) (T7Donors.Lin.negate (pairExcess i j)))
  | .shadow i classes => Nat.ble i 2 && classesOK d κ g i cs 0 classes

/-- The weighted sum of the coefficients of `X_m`. -/
def coefSum (m : ℕ) : List (Row × NQ) → NQ
  | [] => NQ.ofNat 0
  | (r, y) :: rest => NQ.add (NQ.mul y (NQ.ofNat (r.coef m))) (coefSum m rest)

/-- The weighted sum of the bounds. -/
def boundSum (d κ : ℕ) : List (Row × NQ) → Lin
  | [] => Lin.zero
  | (r, y) :: rest => Lin.add (Lin.smul y (r.bound d κ)) (boundSum d κ rest)

/-- The value is one. -/
def isOne (q : NQ) : Bool := NQ.le q (NQ.ofNat 1) && NQ.le (NQ.ofNat 1) q

/-- A tree of cuts with a certificate at each leaf. -/
inductive Tree where
  /-- The piece is empty. -/
  | empty (lam : List (ℕ × NQ))
  /-- The rows with their multipliers bound the objective by `1/12`. -/
  | lp (rows : List (Row × NQ)) (lam : List (ℕ × NQ))
  /-- The cut `s ≥ 0` on the left and `s ≤ 0` on the right. -/
  | split (s : Lin) (l r : Tree)

/-- A tree passes for the type `(d, κ, g)` under the constraints `cs`. -/
def Tree.ok (d κ g : ℕ) : List Lin → Tree → Bool
  | cs, .empty lam => positive cs lam Lin.zero
  | cs, .lp rows lam => rows.all (fun r => r.1.ok d κ g cs) &&
      isOne (coefSum 0 rows) && isOne (coefSum 1 rows) && isOne (coefSum 2 rows) &&
      nonneg cs lam (Lin.sub ⟨SQ.ofNQ ⟨1, 11⟩, SQ.ofNat 0, SQ.negate (SQ.ofNat 1), SQ.ofNat 0⟩
        (boundSum d κ rows))
  | cs, .split s l r => Tree.ok d κ g (s :: cs) l && Tree.ok d κ g (T7Donors.Lin.negate s :: cs) r

/-- The trees of the thresholds `t, t + 1, …` pass, and there is one for every threshold. -/
def treesOK (d κ g : ℕ) (bs : List Lin) (hs : List ℕ) : ℕ → List Tree → Bool
  | t, [] => Nat.beq t (hs.length + 1)
  | t, tr :: rest => tr.ok d κ g (bs ++ thresholds d κ hs t) && treesOK d κ g bs hs (t + 1) rest

/-- A type `(d, κ, g)` with the trees of its thresholds. -/
structure Entry where
  /-- The difference step. -/
  d : ℕ
  /-- The Lev parameter. -/
  κ : ℕ
  /-- The `gcd` of the step and the residue of the least element. -/
  g : ℕ
  /-- The trees of the thresholds `0, 1, …`. -/
  trees : List Tree

/-- A type passes on the band `[lo, hi]` with arities up to `hmax`. -/
def Entry.ok (e : Entry) (lo hi : NQ) (hmax : ℕ) : Bool :=
  treesOK e.d e.κ e.g (base lo hi e.d e.κ) (arities e.d e.κ e.g hmax) 0 e.trees

/-- A band with its types. -/
structure Piece where
  /-- The least scale. -/
  lo : NQ
  /-- The greatest scale. -/
  hi : NQ
  /-- The greatest arity of a threshold. -/
  hmax : ℕ
  /-- Every type has `d κ < M`. -/
  M : ℕ
  /-- The types. -/
  entries : List Entry

/-- Some `u < d` prime to `d` with `u ρ ≡ gcd(ρ, d)` modulo `d`. -/
def hasUnit (d ρ : ℕ) : Bool :=
  (List.range d).any fun u => Nat.beq (Nat.gcd u d) 1 && Nat.beq (u * ρ % d) (Nat.gcd ρ d % d)

/-- The checks at one end: `π > 0` and `23/60 - 4x ≤ M π`. -/
def endOK (M : ℕ) (x : NQ) : Bool :=
  SQ.lt (SQ.ofNat 0) (Cert8A.Aff.eval ⟨capPi.c₀, capPi.ca⟩ x) &&
    SQ.le (SQ.sub (SQ.ofNQ ⟨23, 59⟩) (SQ.nsmul 4 (SQ.ofNQ x)))
      (SQ.nsmul M (Cert8A.Aff.eval ⟨capPi.c₀, capPi.ca⟩ x))

/-- The band's ends pass, and every type `(d, κ)` with `d κ < M` has `d ∣ 420` and, for every
residue `ρ < d`, a unit taking `ρ` to `gcd(ρ, d)` and an entry `(d, κ, gcd(ρ, d))`. -/
def Piece.basicOK (P : Piece) : Bool :=
  NQ.lt (NQ.ofNat 0) P.lo && NQ.le P.lo P.hi && endOK P.M P.lo && endOK P.M P.hi &&
    (List.range P.M).all fun d => (List.range P.M).all fun κ =>
      Nat.beq d 0 || Nat.beq κ 0 || Nat.ble P.M (d * κ) ||
        (Nat.beq (420 % d) 0 && (List.range d).all fun ρ => hasUnit d ρ &&
          P.entries.any fun e => Nat.beq e.d d && Nat.beq e.κ κ && Nat.beq e.g (Nat.gcd ρ d))

end Erdos361.Certificates.T7Z2
