module

public import Erdos361.UpperBound.Shared.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation

/-! # Order-nine singleton weights -/

@[expose] public section

open scoped BigOperators

namespace Erdos361

/-- Twelve times the required minimum total weight for `k` singleton labels. -/
def orderNineWeightFloor (k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | _ => 10

/-- Three pure triples, three pure sextuples, and three mixed triples reach target 3. -/
private def nineWords : Fin 9 → List (ZMod 9) :=
  ![[1, 1, 1], [4, 4, 4], [7, 7, 7], List.replicate 6 2, List.replicate 6 8,
    List.replicate 6 5, [2, 2, 8], [8, 8, 5], [5, 5, 2]]

/-- The twelve-scaled weights of the pure and mixed words selected by the singleton set. -/
private def nineWeights (L : Finset (ZMod 9)) : Fin 9 → ℕ :=
  let sextuples := ({2, 8, 5} : Finset (ZMod 9)).filter (· ∈ L)
  let triple r := if r ∈ L then 4 else 0
  let sextuple r t := if r ∉ L then 0 else
    if sextuples.card = 1 then 2 else if sextuples.card = 2 ∧ t ∉ L then 1 else 0
  let mixed r t := if r ∈ L ∧ t ∈ L then if sextuples.card = 2 then 6 else 4 else 0
  ![triple 1, triple 4, triple 7, sextuple 2 8, sextuple 8 5, sextuple 5 2,
    mixed 2 8, mixed 8 5, mixed 5 2]

/-- The finite-weight conclusion for any choice of words and weights. -/
def OrderNineSingletonCover (L : Finset (ZMod 9)) (b : ZMod 9) (word : Fin 9 → List (ZMod 9))
    (weight : Fin 9 → ℕ) : Prop :=
  (∀ i, 0 < weight i → 3 ≤ (word i).length ∧ (word i).sum = b ∧ ∀ r ∈ word i, r ∈ L) ∧
  (∀ r : ZMod 9, ∑ i, weight i * (word i).count r = if r ∈ L then 12 else 0) ∧
  orderNineWeightFloor L.card ≤ ∑ i, weight i ∧ (∑ i, weight i) ≤ 12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The explicit small word menu works for every admissible singleton support. -/
private theorem nineWeights_valid : ∀ L : Finset (ZMod 9), L ⊆ {1, 2, 4, 5, 7, 8} →
    ¬ (1 ∈ L ∧ 2 ∈ L) → ¬ (4 ∈ L ∧ 8 ∈ L) → ¬ (5 ∈ L ∧ 7 ∈ L) →
    OrderNineSingletonCover L 3 nineWords (nineWeights L) := by
  unfold OrderNineSingletonCover
  decide +kernel

/-- **Target 3.** A set of singletons has a nonnegative word cover whose weights, in units of
twelfths, give total multiplicity one on each singleton. -/
theorem orderNineSingletonCover_three (L : Finset (ZMod 9)) (hL : L ⊆ {1, 2, 4, 5, 7, 8})
    (h12 : ¬ (1 ∈ L ∧ 2 ∈ L)) (h48 : ¬ (4 ∈ L ∧ 8 ∈ L)) (h57 : ¬ (5 ∈ L ∧ 7 ∈ L)) :
    ∃ word weight, OrderNineSingletonCover L 3 word weight :=
  ⟨nineWords, nineWeights L, nineWeights_valid L hL h12 h48 h57⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Negate the same menu and select weights on the negated support to reach target six. -/
private theorem nineWeights_neg_valid : ∀ L : Finset (ZMod 9), L ⊆ {1, 2, 4, 5, 7, 8} →
    ¬ (7 ∈ L ∧ 8 ∈ L) → ¬ (1 ∈ L ∧ 5 ∈ L) → ¬ (2 ∈ L ∧ 4 ∈ L) →
    OrderNineSingletonCover L 6 (fun i => (nineWords i).map Neg.neg) (nineWeights (L.image Neg.neg)) := by
  unfold OrderNineSingletonCover
  decide +kernel

/-- **Target 6.** The negated word cover has the same multiplicities and total-weight guarantees
with the complementary pairs for target six. -/
theorem orderNineSingletonCover_six (L : Finset (ZMod 9)) (hL : L ⊆ {1, 2, 4, 5, 7, 8})
    (h78 : ¬ (7 ∈ L ∧ 8 ∈ L)) (h15 : ¬ (1 ∈ L ∧ 5 ∈ L)) (h24 : ¬ (2 ∈ L ∧ 4 ∈ L)) :
    ∃ word weight, OrderNineSingletonCover L 6 word weight :=
  ⟨fun i => (nineWords i).map Neg.neg, nineWeights (L.image Neg.neg),
    nineWeights_neg_valid L hL h78 h15 h24⟩

end Erdos361
