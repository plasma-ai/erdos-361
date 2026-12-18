module

public import Erdos361.Certificates.Row3Supports.Checker

/-! # The tripled pair of row 3: the checker

The tripled pair uses one height table.
A key is a core `l ∋ 0` of order `e` omitting the target `b` in its
triple sums. Each class of the `k`-fold core sums has a tail from `k H₁`, `H₁ = 153/440`, for
`k ≤ 4`. The label masses `w_r` of the prefix through `c = 67/220` then obey:

* caps: `w_0 ≤ c`, and `w_r ≤ (c - f_r)₊` for a present label `r ≠ 0`, where the floor `f_r` is
  the largest `(1 - k H₁)/q` with `b - q r` in the `k`-fold sums, `k ≤ 2`, and also
  `w_r ≤ max((c - 1/q)₊, (1/q - f_r)₊)` when `q ≥ 2` copies of `r` hit `b`;
* words: `∑ w_r ≤ m c - 1 + k H₁` for a word of `m` present labels whose sum leaves `b` in the
  class of a `k`-fold sum;
* zero words: `w_0 + ∑ w_r ≤ (m c - 1)₊ + H₁` for a word of `m` present labels summing to `b`.

A split tree decides which labels are present. Its leaves bound the total `∑ w_r` over the
labels not decided absent by `μ e`, `μ = 3/55`: by the caps (`bound`), by a dual of rows with
natural weights over a common denominator (`dual`), or by a word whose bound is negative
(`negative`). The masks of the `k`-fold sums and the caps are recorded and checked. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Triples

open Row3Supports (powerFrom)
open Row3Caps (cut mu one)

/-- The tail height `k H₁`, `H₁ = 153/440`, of the classes of the `k`-fold core sums. -/
def tail (k : ℕ) : NQ := ⟨Nat.mul 153 k, 439⟩

/-- The residue of `b - x` modulo `e`, for `b < e`. -/
def gap (e b x : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add b e) (Nat.mod x e)) e

/-- The mask entry `k` of the recorded masks, for `1 ≤ k`. -/
def mask (masks : List ℕ) (k : ℕ) : ℕ := masks.getD (Nat.sub k 1) 0

/-- The floor contribution of `q` copies of a label leaving the residue `t`. -/
def floorAt (masks : List ℕ) (q t : ℕ) : NQ :=
  cond (Nat.testBit (mask masks 1) t) ⟨287, Nat.sub (Nat.mul 440 q) 1⟩
    (cond (Nat.testBit (mask masks 2) t) ⟨134, Nat.sub (Nat.mul 440 q) 1⟩ (NQ.ofNat 0))

/-- The floor of a label `r`: the largest contribution over `1 ≤ q ≤ e`. -/
def floorOf (e b : ℕ) (masks : List ℕ) (r : ℕ) : NQ :=
  (List.range e).foldr (fun i acc => NQ.max (floorAt masks (i + 1) (gap e b (Nat.mul (i + 1) r))) acc)
    (NQ.ofNat 0)

/-- The symmetric bound of `q` copies of a label with floor `f`. -/
def symmetric (q : ℕ) (f : NQ) : NQ :=
  NQ.max (NQ.tsub cut ⟨1, Nat.sub q 1⟩) (NQ.tsub ⟨1, Nat.sub q 1⟩ f)

/-- The cap of a nonzero label `r`. -/
def capOf (e b : ℕ) (masks : List ℕ) (r : ℕ) : NQ :=
  let f := floorOf e b masks r
  (List.range e).foldr (fun i acc =>
      cond (Nat.ble 1 i && Nat.beq (Nat.mod (Nat.mul (i + 1) r) e) b)
        (NQ.min (symmetric (i + 1) f) acc) acc)
    (NQ.tsub cut f)

/-- A weighted row: `0` a cap of its one label, `1` a word reaching a `k`-fold class, `2` a zero
word. -/
structure Row where
  /-- `0` cap, `1` word, `2` zero word. -/
  kind : ℕ
  /-- The labels of the word, or the one capped label. -/
  labels : List ℕ
  /-- The depth `k` of the class of the word. -/
  depth : ℕ
  /-- The weight, over the leaf's denominator. -/
  weight : ℕ

/-- A split tree on the present labels. -/
inductive Tree where
  /-- The caps of the labels not decided absent. -/
  | bound
  /-- A word of present labels reaching a `k`-fold class with a negative bound. -/
  | negative (word : List ℕ) (depth : ℕ)
  /-- Weighted rows over a common denominator. -/
  | dual (den : ℕ) (rows : List Row)
  /-- A label decided present (first) or absent (second). -/
  | split (label : ℕ) (present absent : Tree)

/-- A key with its masks of the `k`-fold sums, `k = 1, …, 4`, its caps and its tree. -/
structure Key where
  /-- The order `e`. -/
  order : ℕ
  /-- The target `b`. -/
  target : ℕ
  /-- The core, including zero. -/
  support : List ℕ
  /-- The masks of the `k`-fold sums of the core. -/
  masks : List ℕ
  /-- The caps of the labels `0, …, e - 1`. -/
  caps : List NQ
  /-- The split tree. -/
  tree : Tree

/-- The value `m c + k H₁` of a word of `m` labels reaching a `k`-fold class. -/
def wordValue (m k : ℕ) : NQ := NQ.add (NQ.nsmul m cut) (tail k)

/-- The bound of a row. -/
def Row.bound (caps : List NQ) (p : Row) : NQ :=
  match p.kind with
  | 0 => caps.getD (p.labels.headD 0) (NQ.ofNat 0)
  | 1 => NQ.tsub (wordValue p.labels.length p.depth) one
  | _ => NQ.add (NQ.tsub (NQ.nsmul p.labels.length cut) one) (tail 1)

/-- The load of a row on the label `r`. -/
def Row.coeff (p : Row) (r : ℕ) : ℕ :=
  Nat.add (p.labels.count r) (cond (Nat.beq p.kind 2 && Nat.beq r 0) 1 0)

/-- The validity of a row whose word labels are present. -/
def Row.valid (e b : ℕ) (masks : List ℕ) (present : List ℕ) (p : Row) : Bool :=
  match p.kind with
  | 0 => Nat.beq p.labels.length 1
  | 1 => !p.labels.isEmpty && p.labels.all present.contains && Nat.ble 1 p.depth &&
      Nat.ble p.depth 4 && Nat.testBit (mask masks p.depth) (gap e b p.labels.sum) &&
      NQ.le one (wordValue p.labels.length p.depth)
  | 2 => !p.labels.isEmpty && p.labels.all present.contains && Nat.beq (Nat.mod p.labels.sum e) b
  | _ => false

/-- The columns of a leaf: the labels below `e` not decided absent. -/
def columns (e : ℕ) (absent : List ℕ) : List ℕ := (List.range e).filter fun r => !absent.contains r

/-- The check of a tree with present and absent labels. -/
def treeOK (K : Key) (present absent : List ℕ) : Tree → Bool
  | .bound =>
    NQ.le (((columns K.order absent).map fun r => K.caps.getD r (NQ.ofNat 0)).foldr NQ.add
      (NQ.ofNat 0)) (NQ.nsmul K.order mu)
  | .negative word depth =>
    !word.isEmpty && word.all present.contains && Nat.ble 1 depth && Nat.ble depth 4 &&
      Nat.testBit (mask K.masks depth) (gap K.order K.target word.sum) &&
      NQ.lt (wordValue word.length depth) one
  | .dual den rows =>
    Nat.ble 1 den && rows.all (Row.valid K.order K.target K.masks present) &&
      (columns K.order absent).all (fun r => Nat.beq (K.caps.getD r (NQ.ofNat 0)).num 0 ||
        Nat.ble den ((rows.map fun p => Nat.mul p.weight (p.coeff r)).sum)) &&
      NQ.le ((rows.map fun p => NQ.nsmul p.weight (p.bound K.caps)).foldr NQ.add (NQ.ofNat 0))
        (NQ.nsmul den (NQ.nsmul K.order mu))
  | .split r yes no =>
    Nat.ble 1 r && Nat.blt r K.order && !present.contains r && !absent.contains r &&
      treeOK K (r :: present) absent yes && treeOK K present (r :: absent) no

/-- The check of a key: its masks, its caps and its tree. -/
def keyOK (K : Key) : Bool :=
  Nat.blt 0 K.order && Nat.blt K.target K.order && K.support.all (fun r => Nat.blt r K.order) &&
    Nat.beq K.caps.length K.order &&
    K.masks == (List.range 4).map (fun k => powerFrom K.order 1 K.support (k + 1)) &&
    NQ.le cut (K.caps.getD 0 (NQ.ofNat 0)) &&
    (List.range K.order).all (fun r => Nat.beq r 0 ||
      NQ.le (capOf K.order K.target K.masks r) (K.caps.getD r (NQ.ofNat 0))) &&
    treeOK K [] [] K.tree

end Erdos361.Certificates.Row3Triples
