module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs

/-! # Sevenfold rank exceptions of row 0 (generated)

At an order below `22` that does not divide `60060`, a support satisfying the sevenfold
quotient bound with density above `3/17` has two labels at order `9` or three at order `16`.
For order `16` there is one theorem for each label `p`. The sevenfold sums contain every
nonzero target of a multiple of `60060`, with the possible exception of the target `8` at
order `16` for a support with an odd label. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0SevenRank

/-- Order `9`: the sevenfold of `{0, p}` contains the targets `3` and `6`. -/
theorem order9_hits : ∀ p : ZMod 9, ({0, p} : Finset (ZMod 9)).card = 2 →
    (3 : ZMod 9) ∈ 7 • ({0, p} : Finset (ZMod 9)) ∧
      (6 : ZMod 9) ∈ 7 • ({0, p} : Finset (ZMod 9)) := by
  decide +kernel

/-- Order `16` with `p = 0`. -/
theorem order16_hits_0 : ∀ q : ZMod 16, ({0, 0, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 0, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 0, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 0, q} : Finset (ZMod 16)) ∨
        (0 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 1`. -/
theorem order16_hits_1 : ∀ q : ZMod 16, ({0, 1, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 1, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 1, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 1, q} : Finset (ZMod 16)) ∨
        (1 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 2`. -/
theorem order16_hits_2 : ∀ q : ZMod 16, ({0, 2, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 2, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 2, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 2, q} : Finset (ZMod 16)) ∨
        (2 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 3`. -/
theorem order16_hits_3 : ∀ q : ZMod 16, ({0, 3, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 3, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 3, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 3, q} : Finset (ZMod 16)) ∨
        (3 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 4`. -/
theorem order16_hits_4 : ∀ q : ZMod 16, ({0, 4, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 4, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 4, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 4, q} : Finset (ZMod 16)) ∨
        (4 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 5`. -/
theorem order16_hits_5 : ∀ q : ZMod 16, ({0, 5, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 5, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 5, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 5, q} : Finset (ZMod 16)) ∨
        (5 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 6`. -/
theorem order16_hits_6 : ∀ q : ZMod 16, ({0, 6, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 6, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 6, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 6, q} : Finset (ZMod 16)) ∨
        (6 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 7`. -/
theorem order16_hits_7 : ∀ q : ZMod 16, ({0, 7, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 7, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 7, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 7, q} : Finset (ZMod 16)) ∨
        (7 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 8`. -/
theorem order16_hits_8 : ∀ q : ZMod 16, ({0, 8, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 8, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 8, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 8, q} : Finset (ZMod 16)) ∨
        (8 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 9`. -/
theorem order16_hits_9 : ∀ q : ZMod 16, ({0, 9, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 9, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 9, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 9, q} : Finset (ZMod 16)) ∨
        (9 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 10`. -/
theorem order16_hits_10 : ∀ q : ZMod 16, ({0, 10, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 10, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 10, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 10, q} : Finset (ZMod 16)) ∨
        (10 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 11`. -/
theorem order16_hits_11 : ∀ q : ZMod 16, ({0, 11, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 11, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 11, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 11, q} : Finset (ZMod 16)) ∨
        (11 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 12`. -/
theorem order16_hits_12 : ∀ q : ZMod 16, ({0, 12, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 12, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 12, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 12, q} : Finset (ZMod 16)) ∨
        (12 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 13`. -/
theorem order16_hits_13 : ∀ q : ZMod 16, ({0, 13, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 13, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 13, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 13, q} : Finset (ZMod 16)) ∨
        (13 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 14`. -/
theorem order16_hits_14 : ∀ q : ZMod 16, ({0, 14, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 14, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 14, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 14, q} : Finset (ZMod 16)) ∨
        (14 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

/-- Order `16` with `p = 15`. -/
theorem order16_hits_15 : ∀ q : ZMod 16, ({0, 15, q} : Finset (ZMod 16)).card = 3 →
    (4 : ZMod 16) ∈ 7 • ({0, 15, q} : Finset (ZMod 16)) ∧
      (12 : ZMod 16) ∈ 7 • ({0, 15, q} : Finset (ZMod 16)) ∧
      ((8 : ZMod 16) ∈ 7 • ({0, 15, q} : Finset (ZMod 16)) ∨
        (15 : ZMod 16).val % 2 = 1 ∨ q.val % 2 = 1) := by
  decide +kernel

end Erdos361.Certificates.Row0SevenRank
