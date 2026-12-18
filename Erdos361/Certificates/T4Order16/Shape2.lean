module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs

/-! # Literal exclusion at order sixteen, shape 2 (generated)

The short set `{0, p}` and the long set `{0, q, r}`, one theorem for each label `p`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Order16

/-- Shape 2 with `p = 0`. -/
theorem shape2_hits_0 : ∀ q r : ZMod 16,
    let X := (({0, 0} : Finset (ZMod 16)) + {0, 0}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 1`. -/
theorem shape2_hits_1 : ∀ q r : ZMod 16,
    let X := (({0, 1} : Finset (ZMod 16)) + {0, 1}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 2`. -/
theorem shape2_hits_2 : ∀ q r : ZMod 16,
    let X := (({0, 2} : Finset (ZMod 16)) + {0, 2}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 3`. -/
theorem shape2_hits_3 : ∀ q r : ZMod 16,
    let X := (({0, 3} : Finset (ZMod 16)) + {0, 3}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 4`. -/
theorem shape2_hits_4 : ∀ q r : ZMod 16,
    let X := (({0, 4} : Finset (ZMod 16)) + {0, 4}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 5`. -/
theorem shape2_hits_5 : ∀ q r : ZMod 16,
    let X := (({0, 5} : Finset (ZMod 16)) + {0, 5}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 6`. -/
theorem shape2_hits_6 : ∀ q r : ZMod 16,
    let X := (({0, 6} : Finset (ZMod 16)) + {0, 6}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 7`. -/
theorem shape2_hits_7 : ∀ q r : ZMod 16,
    let X := (({0, 7} : Finset (ZMod 16)) + {0, 7}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 8`. -/
theorem shape2_hits_8 : ∀ q r : ZMod 16,
    let X := (({0, 8} : Finset (ZMod 16)) + {0, 8}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 9`. -/
theorem shape2_hits_9 : ∀ q r : ZMod 16,
    let X := (({0, 9} : Finset (ZMod 16)) + {0, 9}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 10`. -/
theorem shape2_hits_10 : ∀ q r : ZMod 16,
    let X := (({0, 10} : Finset (ZMod 16)) + {0, 10}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 11`. -/
theorem shape2_hits_11 : ∀ q r : ZMod 16,
    let X := (({0, 11} : Finset (ZMod 16)) + {0, 11}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 12`. -/
theorem shape2_hits_12 : ∀ q r : ZMod 16,
    let X := (({0, 12} : Finset (ZMod 16)) + {0, 12}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 13`. -/
theorem shape2_hits_13 : ∀ q r : ZMod 16,
    let X := (({0, 13} : Finset (ZMod 16)) + {0, 13}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 14`. -/
theorem shape2_hits_14 : ∀ q r : ZMod 16,
    let X := (({0, 14} : Finset (ZMod 16)) + {0, 14}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

/-- Shape 2 with `p = 15`. -/
theorem shape2_hits_15 : ∀ q r : ZMod 16,
    let X := (({0, 15} : Finset (ZMod 16)) + {0, 15}) +
      (({0, q, r} : Finset (ZMod 16)) + {0, q, r})
    7 ≤ X.card → 2 * X.card + 2 ≤ 16 →
      (4 : ZMod 16) ∈ X + X ∧ (8 : ZMod 16) ∈ X + X ∧ (12 : ZMod 16) ∈ X + X := by
  decide +kernel

end Erdos361.Certificates.T4Order16
