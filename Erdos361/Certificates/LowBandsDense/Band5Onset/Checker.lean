module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Keys
public import Erdos361.Certificates.LowBandsDense.Band5Transport.Checker

/-! # Exact onset duals for aperiodic Band 5 join survivors -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

open Band5Transport (Column columns label Word wordOK)

/-- The join cutoff. -/
noncomputable def u : ℝ := 4 / 21

/-- Read a support mask in increasing order. -/
def labels (d mask : ℕ) : List ℕ := (List.range d).filter fun i => mask.testBit i

/-- The shifted label supplied by the dense donor pair. -/
def shiftedTarget (d b r : ℕ) : ℕ := (b + d - (2 * r) % d) % d

/-- Three additional support letters complete a pair to the normalized target. -/
def Completes (d b : ℕ) (A : List ℕ) (i j : ℕ) : Prop :=
  ∃ a ∈ A, ∃ q ∈ A, ∃ c ∈ A, (i + j + a + q + c) % d = b

/-- The fine labels over a given coarser residue. -/
def fiber (A : List ℕ) (e q : ℕ) : List ℕ := A.filter fun i => i % e == q

/-- Unscaled physical inequalities at the join, including the smaller missing orders. -/
structure Physical (d b r : ℕ) (A : List ℕ) (a : ℝ) (m z : ℕ → ℝ) : Prop where
  scale_nonneg : 0 ≤ a
  scale_le : a ≤ 5 / 42
  mass_nonneg : ∀ i ∈ A, 0 ≤ m i
  onset : ∀ i ∈ A, a ≤ z i
  box : ∀ i ∈ A, m i + z i ≤ u
  zero_onset : z 0 = a
  closure : ∀ W, Word A W →
    (if label d W ∈ A then z (label d W) else u) ≤ (W.map z).sum
  shifted : ∀ W, Word A W → label d W = shiftedTarget d b r →
    1 - 2 * u + a ≤ (W.map z).sum
  pair : ∀ i ∈ A, ∀ j ∈ A, (i + j) % d ∉ A ∨ Completes d b A i j → m i + m j ≤ u
  strip : ∀ i ∈ A, Completes d b A i i → 2 * m i ≤ u - z i + a / 2
  coarse : ∀ e q, 2 ≤ e → e < d → e ∣ d → b % e ≠ 0 → q < e →
    ((fiber A e q).map m).sum ≤ ((d / e : ℕ) : ℝ) * (u / 2 - a / 4)
  coarseAbsent : ∀ e q, 2 ≤ e → e < d → e ∣ d → b % e ≠ 0 → q < e →
    (∀ i ∈ A, i % e ≠ (2 * q) % e) →
    ((fiber A e q).map m).sum ≤ ((d / e : ℕ) : ℝ) * (u / 4 + a / 4)
  zero : u < 2 * m 0 → ∀ W, Word A W → label d W = b →
    1 ≤ 2 * (u - m 0) + (W.map z).sum
  dense : ∀ i ∈ A, i ≠ 0 → u < 2 * m i → ∀ W, Word A W → label d W = b →
    2 ≤ W.count i → 1 ≤ (W.length : ℝ) * u - (W.map m).sum

/-- Certificate rows, with the upper bounds also used to repair dual loads. -/
inductive Row where
  | upper (c : Column)
  | box (i : ℕ)
  | onset (i : ℕ)
  | zeroOnset
  | closure (W : List ℕ)
  | shifted (W : List ℕ)
  | pair (i j : ℕ)
  | half (i : ℕ)
  | strip (i : ℕ)
  | coarse (e q : ℕ)
  | coarseAbsent (e q : ℕ)
  | zero (W : List ℕ)
  | dense (i : ℕ) (W : List ℕ)
  | sparseHalf (i : ℕ)
  | denseHalf (i : ℕ)

/-- The individual upper bound on a scaled column. -/
def upperBound : Column → ℤ
  | .cutoff => 5
  | _ => 8

/-- Column occurrences representing the signed coefficients of a row. -/
def Row.terms (d : ℕ) (A : List ℕ) : Row → List Column × List Column
  | .upper c => ([c], [])
  | .box i => ([.mass i], [.onset i])
  | .onset i => ([.onset i, .cutoff], [])
  | .zeroOnset => ([], [.onset 0, .cutoff])
  | .closure W => (W.map Column.onset,
    if label d W ∈ A then [.onset (label d W)] else [])
  | .shifted W => (.cutoff :: W.map Column.onset, [])
  | .pair i j => ([.mass i, .mass j], [])
  | .half i | .sparseHalf i => ([.mass i], [])
  | .strip i => (List.replicate 4 (.mass i), [.onset i, .onset i, .cutoff])
  | .coarse e q => ((fiber A e q).flatMap (fun i => List.replicate 4 (.mass i)) ++
    List.replicate (d / e) .cutoff, [])
  | .coarseAbsent e q => ((fiber A e q).flatMap (fun i => List.replicate 4 (.mass i)),
    List.replicate (d / e) .cutoff)
  | .zero W => (.mass 0 :: .mass 0 :: W.map Column.mass, [])
  | .dense _ W => (W.map Column.mass, [])
  | .denseHalf i => ([], [.mass i])

/-- Right side of a scaled row. -/
def Row.bound (d : ℕ) : Row → ℤ
  | .upper c => upperBound c
  | .onset _ | .pair _ _ => 8
  | .zeroOnset => -8
  | .closure W => 8 * ((W.length : ℤ) - 1)
  | .shifted W => 8 * (W.length : ℤ) - 26
  | .half _ | .sparseHalf _ => 4
  | .coarse e _ => 16 * ((d / e : ℕ) : ℤ)
  | .coarseAbsent e _ => 8 * ((d / e : ℕ) : ℤ)
  | .zero W => 8 * ((W.length : ℤ) + 2) - 42
  | .dense _ W => 8 * (W.length : ℤ) - 42
  | .denseHalf _ => -4
  | _ => 0

/-- Check for a complementary triple word. -/
def completes (d b : ℕ) (A : List ℕ) (i j : ℕ) : Bool :=
  A.any fun a => A.any fun q => A.any fun c => (i + j + a + q + c) % d == b

/-- Check that a smaller order is a missing divisor of the current order. -/
def coarseOK (d b e : ℕ) : Bool :=
  decide (2 ≤ e) && decide (e < d) && decide (e ∣ d) && b % e != 0

/-- Check the hypotheses needed for one row. -/
def rowOK (d b r : ℕ) (A sparse dense : List ℕ) : Row → Bool
  | .upper c => (columns A).contains c
  | .box i | .onset i => A.contains i
  | .zeroOnset => A.contains 0
  | .closure W => wordOK A W
  | .shifted W => wordOK A W && label d W == shiftedTarget d b r
  | .pair i j => A.contains i && A.contains j &&
    (!(A.contains ((i + j) % d)) || completes d b A i j)
  | .half i | .strip i => A.contains i && completes d b A i i
  | .coarse e q => coarseOK d b e && decide (q < e)
  | .coarseAbsent e q => coarseOK d b e && decide (q < e) && A.all (fun i => i % e != (2 * q) % e)
  | .zero W => dense.contains 0 && wordOK A W && label d W == b
  | .dense i W => A.contains i && i != 0 && dense.contains i &&
    wordOK A W && label d W == b && decide (2 ≤ W.count i)
  | .sparseHalf i => sparse.contains i
  | .denseHalf i => dense.contains i

/-- Column coefficient in the difference of two occurrence lists. -/
def coeff (terms : List Column × List Column) (c : Column) : ℤ :=
  (terms.1.count c : ℤ) - (terms.2.count c : ℤ)

/-- A weighted list of typed rows. Multipliers have one common denominator. -/
abbrev Dual := List (Row × ℕ)

/-- A bounded or infeasible dual leaf, or a split at half mass. -/
inductive Tree where
  | dual (empty : Bool) (scale : ℕ) (rows : Dual)
  | split (i : ℕ) (left right : Tree)

/-- Check coefficient dominance and the scaled bound, after upper box rows repair the loads. -/
def dualOK (d b r : ℕ) (A sparse dense : List ℕ) (empty : Bool) (scale : ℕ)
    (dual : Dual) : Bool :=
  decide (0 < scale) &&
  dual.all (fun (row, _) => rowOK d b r A sparse dense row &&
    (row.terms d A).1.all (fun c => (columns A).contains c) &&
    (row.terms d A).2.all (fun c => (columns A).contains c)) &&
  (columns A).all (fun c => decide
    ((if empty then 0 else (scale : ℤ) * ((A.map Column.mass).count c : ℤ)) ≤
      (dual.map fun t => (t.2 : ℤ) * coeff (t.1.terms d A) c).sum)) &&
  let cost := (dual.map fun t => (t.2 : ℤ) * t.1.bound d).sum
  if empty then decide (cost < 0) else decide (cost ≤ (d : ℤ) * (scale : ℤ))

/-- Check both sides of every half-mass split. -/
def treeOK (d b r : ℕ) (A sparse dense : List ℕ) : Tree → Bool
  | .dual empty scale rows => dualOK d b r A sparse dense empty scale rows
  | .split i left right => A.contains i &&
    treeOK d b r A (i :: sparse) dense left && treeOK d b r A sparse (i :: dense) right

/-- The six two-label order-nine survivors use the direct conductor argument. -/
def sharpOK (d b : ℕ) (A : List ℕ) : Bool :=
  match A with
  | [0, i] => d == 9 && b == 3 && i != 0 && !(A.contains ((i + i) % d)) &&
    label d (List.replicate 6 i) == b
  | _ => false

/-- A witness for one survivor. -/
abbrev Entry := Case × Option Tree

/-- Check one witness. -/
def entryOK : Entry → Bool
  | ((d, b, r, mask), some tree) => treeOK d b r (labels d mask) [] [] tree
  | ((d, b, _, mask), none) => sharpOK d b (labels d mask)

end Erdos361.Certificates.Band5Onset
