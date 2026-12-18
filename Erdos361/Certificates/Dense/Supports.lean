module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Dense-prefix supports of orders 11 and 22 at the join

For `420 ∣ n` at the join `S = 921/3080`, a
dense prefix has a conductor modulus `d`, a target `b = gcd(d, n)`, and a nonzero support
`E` of residue labels whose sums of at most three labels miss `b`. The only order and target
pairs that the 4620 case does not already cover are `(11, 1)` and `(22, 2)`. For each
support, the normalized prefix mass is at most `((|E| + 1) S - A₀ - ∑ w_r) / d`, where `w_r`
is the width of label `r` and the zero class has width `S - A₀`.

The two families of width inequalities are a floor
`w_r ≥ 1/h` from the least multiple `h r ≡ b`, and `∑ h_r w_r ≥ 1 - δ_d` for every word `h`
whose labels sum to `b`, where `δ_d` is the conductor height. At the four late-eleven
supports of order 22 the words omit label 11, whose width is at least `4/63 - δ_22`
instead. `WidthsHold` states these inequalities. The two
exceptional supports of order 11 have a separate bound, `exceptional_cap`.
-/

@[expose] public section

namespace Erdos361.Certificates.Dense

/-- The cutoff `S = 921/3080` at the join. -/
def anchor : ℚ := 921 / 3080

/-- The bound `B = 3/56` on the normalized prefix mass. -/
def benchmark : ℚ := 3 / 56

/-- The width `A₀` deducted from the zero class. -/
def zeroLoss : ℚ := 414127999 / 32541250000

/-- The conductor height `δ_d = 2k / (2 (k + 1) d - 3)` with `k = ⌊30/d⌋`. -/
def conductor (d : ℕ) : ℚ := 2 * (30 / d : ℕ) / (2 * ((30 / d : ℕ) + 1) * d - 3)

/-- The labels of a support and zero cannot sum, three at a time, to the target `b`
modulo `d`. -/
def Admissible (d b : ℕ) (E : Finset ℕ) : Prop :=
  ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, ∀ z ∈ insert 0 E, (x + y + z) % d ≠ b

/-- The two order-11 supports with their own bound. -/
def Exceptional (d : ℕ) (E : Finset ℕ) : Prop :=
  d = 11 ∧ (E = {9, 10} ∨ E = {8, 9, 10})

/-- The four order-22 supports whose label 11 is treated as starting late. -/
def LateEleven (d : ℕ) (E : Finset ℕ) : Prop :=
  d = 22 ∧ (E = {5, 7, 9, 11, 16, 18, 20} ∨ E = {5, 7, 9, 11, 18, 20} ∨
    E = {7, 9, 11, 16, 18, 20} ∨ E = {7, 9, 11, 18, 20})

/-- The width floor `1/h` of label `r`, for the least `1 ≤ h < d` with `h r ≡ b`, or zero if
there is none. -/
def floorWidth (d b r : ℕ) : ℚ :=
  match (List.range' 1 (d - 1)).find? (fun h => h * r % d == b) with
  | some h => 1 / h
  | none => 0

/-- The labels that carry word inequalities: the support, without label 11 at the
late-eleven supports. -/
noncomputable def wordLabels (d : ℕ) (E : Finset ℕ) : Finset ℕ := by
  classical
  exact if LateEleven d E then E.erase 11 else E

/-- The width inequalities for the support `E` of order `d` and
target `b`. -/
def WidthsHold (d b : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ r ∈ wordLabels d E, (floorWidth d b r : ℝ) ≤ w r) ∧
    (∀ h : ℕ → ℕ, (∑ r ∈ wordLabels d E, h r * r) % d = b →
      ((1 - conductor d : ℚ) : ℝ) ≤ ∑ r ∈ wordLabels d E, (h r : ℝ) * w r) ∧
    (LateEleven d E → ((4 / 63 - conductor 22 : ℚ) : ℝ) ≤ w 11)

/-- Widths that satisfy the inequalities of the support `E` bound the normalized prefix mass
by `B`. -/
def DenseCap (d b : ℕ) (E : Finset ℕ) : Prop :=
  ∀ w : ℕ → ℝ, WidthsHold d b E w →
    ((E.card + 1 : ℕ) * (anchor : ℝ) - zeroLoss - ∑ r ∈ E, w r) / d ≤ benchmark

end Erdos361.Certificates.Dense
