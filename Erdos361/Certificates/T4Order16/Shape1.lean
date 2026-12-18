module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs

/-! # Literal exclusion at order sixteen, shape 1 (generated)

The short set `{0}` and the long set `{0, p, q, r}`, one theorem for each label `p`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Order16

/-- Shape 1 with `p = 0`. -/
theorem shape1_hits_0 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 0, q, r} : Finset (ZMod 16)) + {0, 0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 1`. -/
theorem shape1_hits_1 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 1, q, r} : Finset (ZMod 16)) + {0, 1, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 2`. -/
theorem shape1_hits_2 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 2, q, r} : Finset (ZMod 16)) + {0, 2, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 3`. -/
theorem shape1_hits_3 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 3, q, r} : Finset (ZMod 16)) + {0, 3, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 4`. -/
theorem shape1_hits_4 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 4, q, r} : Finset (ZMod 16)) + {0, 4, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 5`. -/
theorem shape1_hits_5 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 5, q, r} : Finset (ZMod 16)) + {0, 5, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 6`. -/
theorem shape1_hits_6 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 6, q, r} : Finset (ZMod 16)) + {0, 6, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 7`. -/
theorem shape1_hits_7 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 7, q, r} : Finset (ZMod 16)) + {0, 7, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 8`. -/
theorem shape1_hits_8 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 8, q, r} : Finset (ZMod 16)) + {0, 8, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 9`. -/
theorem shape1_hits_9 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 9, q, r} : Finset (ZMod 16)) + {0, 9, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 10`. -/
theorem shape1_hits_10 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 10, q, r} : Finset (ZMod 16)) + {0, 10, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 11`. -/
theorem shape1_hits_11 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 11, q, r} : Finset (ZMod 16)) + {0, 11, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 12`. -/
theorem shape1_hits_12 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 12, q, r} : Finset (ZMod 16)) + {0, 12, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 13`. -/
theorem shape1_hits_13 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 13, q, r} : Finset (ZMod 16)) + {0, 13, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 14`. -/
theorem shape1_hits_14 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 14, q, r} : Finset (ZMod 16)) + {0, 14, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 1 with `p = 15`. -/
theorem shape1_hits_15 : ∀ q r : ZMod 16,
    let X := (({0} : Finset (ZMod 16)) + {0}) +
      (({0, 15, q, r} : Finset (ZMod 16)) + {0, 15, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

end Erdos361.Certificates.T4Order16
