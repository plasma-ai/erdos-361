module

public import Erdos361.Certificates.T6Order50.Cores
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Individual width caps for order-50 cores

The individual caps combine packing with the pure symmetry bounds. `WidthsHold` states
the corresponding inequalities at all fifty residues.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- The cutoff used in the order-50 width test. -/
def cutoff : ℚ := 921 / 3080

/-- The lower bound on the least-element scale. -/
def minimum : ℚ := 414127999 / 32541250000

/-- The first tail height, with the two higher heights equal to `2 H` and `3 H`. -/
def firstHeight : ℚ := 305948484047 / 976237500000

/-- The target on the complementary side of residue `r` modulo 50. -/
def complement (r : ℕ) : ℕ := (60 - r % 50) % 50

/-- Sumset of reduced residue lists modulo 50. -/
def sums (left right : List ℕ) : List ℕ :=
  (List.range 50).filter fun r => left.any fun x => right.contains ((50 + r - x) % 50)

/-- The computational sumset is exact on reduced residue lists. -/
theorem mem_sums_iff {left right : List ℕ} {r : ℕ}
    (hl : ∀ x ∈ left, x < 50) (hr : ∀ y ∈ right, y < 50) :
    r ∈ sums left right ↔ r < 50 ∧ ∃ x ∈ left, ∃ y ∈ right, (x + y) % 50 = r := by
  simp only [sums, List.mem_filter, List.mem_range, List.any_eq_true, List.contains_eq_mem,
    decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hres, x, hx, hy⟩
    refine ⟨hres, x, hx, (50 + r - x) % 50, hy, ?_⟩
    have := hl x hx
    omega
  · rintro ⟨hres, x, hx, y, hy, hsum⟩
    refine ⟨hres, x, hx, ?_⟩
    have := hl x hx
    have := hr y hy
    rwa [show (50 + r - x) % 50 = y by omega]

/-- The least tail height at a residue, or the unused sentinel 3. -/
def tailHeight (core doubled tripled : List ℕ) (r : ℕ) : ℚ :=
  if core.contains r then firstHeight else
  if doubled.contains r then 2 * firstHeight else
  if tripled.contains r then 3 * firstHeight else 3

/-- Individual cap at an eligible residue, using the packing and pure symmetry bounds. -/
def eligibleCap (core doubled tripled : List ℕ) (r : ℕ) : ℚ :=
  let exponents := List.range' 1 50
  let floor := exponents.foldl
    (fun best h => max best ((1 - tailHeight core doubled tripled (complement (h * r))) / h))
    minimum
  let packing := cutoff - floor
  max 0 <| match exponents.find? (fun h => h * r % 50 == 10) with
    | none => packing
    | some h => min packing (max (cutoff - 1 / h) (1 / h - floor))

/-- Individual width cap at every residue, including the zero class and excluded classes. -/
def widthCap (core doubled tripled : List ℕ) (r : ℕ) : ℚ :=
  if r = 0 then cutoff - minimum else
  if doubled.contains (complement r) then 0 else eligibleCap core doubled tripled r

/-- The sum of the individual caps, in normalized prefix-mass units. -/
def directWidth (core : List ℕ) : ℚ :=
  let doubled := sums core core
  let tripled := sums core doubled
  ((List.range 50).map (widthCap core doubled tripled)).sum / 50

/-- The real width inequality at each residue modulo 50. -/
def WidthsHold (core : List ℕ) (w : ℕ → ℝ) : Prop :=
  let doubled := sums core core
  let tripled := sums core doubled
  ∀ r < 50, w r ≤ widthCap core doubled tripled r

/-- Summing the individual real width bounds gives the computed normalized mass bound. -/
theorem normalized_width_le_direct {core : List ℕ} {w : ℕ → ℝ}
    (hw : WidthsHold core w) : (∑ r ∈ Finset.range 50, w r) / 50 ≤ (directWidth core : ℝ) := by
  have sum_eq (f : ℕ → ℚ) (n : ℕ) :
      ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]; simp
  unfold directWidth
  dsimp only
  rw [sum_eq]
  push_cast [Rat.cast_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun r hr => hw r (Finset.mem_range.mp hr)

end Erdos361.Certificates.T6Order50
