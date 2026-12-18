module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
import Erdos361.Certificates.T4Order16.Shape1
import Erdos361.Certificates.T4Order16.Shape2
import Mathlib.Tactic.FinCases

/-! # Literal exclusion at order sixteen

A pair `0 ∈ U ⊆ V` in `ZMod 16` of rank five has `U = {0}` with four labels in `V`, or two
labels in `U` and three in `V`. In both shapes, once the half-word sum
`X = (U + U) + (V + V)` has seven labels and fits the quotient, `X + X` contains every
target `4`, `8` and `12` of a multiple of `420`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Order16

/-- Shape 1: the short set `{0}` and four labels in the long set. -/
theorem shape1_hits (p q r : ZMod 16) :
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, p, q, r} : Finset (ZMod 16)) + {0, p, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  fin_cases p
  exacts [shape1_hits_0 q r, shape1_hits_1 q r, shape1_hits_2 q r, shape1_hits_3 q r, shape1_hits_4 q r,
    shape1_hits_5 q r, shape1_hits_6 q r, shape1_hits_7 q r, shape1_hits_8 q r, shape1_hits_9 q r,
    shape1_hits_10 q r, shape1_hits_11 q r, shape1_hits_12 q r, shape1_hits_13 q r, shape1_hits_14
    q r, shape1_hits_15 q r]

/-- Shape 2: two labels in the short set and three in the long set. -/
theorem shape2_hits (p q r : ZMod 16) :
    let X := (({0, p} : Finset (ZMod 16)) + {0, p}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  fin_cases p
  exacts [shape2_hits_0 q r, shape2_hits_1 q r, shape2_hits_2 q r, shape2_hits_3 q r, shape2_hits_4 q r,
    shape2_hits_5 q r, shape2_hits_6 q r, shape2_hits_7 q r, shape2_hits_8 q r, shape2_hits_9 q r,
    shape2_hits_10 q r, shape2_hits_11 q r, shape2_hits_12 q r, shape2_hits_13 q r, shape2_hits_14
    q r, shape2_hits_15 q r]

end Erdos361.Certificates.T4Order16
