module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Phase-path bounds on the wedge at the join

The phase-path bound for donors of type `(1, 2)` at the join `σ = 59/140` has target
`1/10` on the wedge `7/60 ≤ a ≤ 23/196`.

A box `[a₀, a₁] × [b₀, b₁]` of `(a, β)` with a scheme of `N` vertices and height `H` has a
host: `[a₀, σ]` without the donor gap above `b₁` and the holes defined by the donor words. At time
`t ∈ [0, a₁]`, vertex `i` has seats `m ∈ ℤ` at scales `1/2 + (-1)^i (t - ⌊i/2⌋ β) + m a`,
which over the box fill an interval. A vertex holds a run of `r` seats if `r` consecutive
seats meet the host and the top one straddles `σ`. Paired vertices that both hold seats
obey the pair rule. The bound of the box is `(1/N) ∫₀^{a₁} Z(t) dt`, where
`Z(t)` is the largest total number of seats held. `PhaseBelow` requires a step function
that bounds `Z` off finitely many times and has integral below `N/10`.
-/

@[expose] public section

namespace Erdos361.Certificates.Wedge

/-- The join `σ = 59/140`. -/
def cutoff : ℚ := 59 / 140

/-- The mass threshold `c₀ = 1/84`. -/
def minMass : ℚ := 1 / 84

/-- A box `[a₀, a₁] × [b₀, b₁]` of `(a, β)`. -/
structure Box where
  /-- The least `a`. -/
  a0 : ℚ
  /-- The largest `a`. -/
  a1 : ℚ
  /-- The least `β`. -/
  b0 : ℚ
  /-- The largest `β`. -/
  b1 : ℚ

/-- Compare the four rational endpoints by cross multiplication. -/
instance : DecidableEq Box := fun B C =>
  letI : DecidableEq ℚ := fun _ _ => decidable_of_iff' _ Rat.eq_iff_mul_eq_mul
  decidable_of_iff' (B.a0 = C.a0 ∧ B.a1 = C.a1 ∧ B.b0 = C.b0 ∧ B.b1 = C.b1) (by
    cases B
    cases C
    simp only [Box.mk.injEq])

namespace Box

/-- The mass floor `p_* = max(c₀, (b₀ - a₁)/3, (1 - 8 a₁)/6)`. -/
def massFloor (B : Box) : ℚ := max minMass (max ((B.b0 - B.a1) / 3) ((1 - 8 * B.a1) / 6))

/-- `U_h = 4 a₀ + (h - 4) b₀ + 6 p_*`. -/
def holeUpper (B : Box) (h : ℕ) : ℚ := 4 * B.a0 + ((h : ℚ) - 4) * B.b0 + 6 * B.massFloor

/-- `L_h = (h - 4) a₁ + 4 b₁ - 6 p_*`. -/
def holeLower (B : Box) (h : ℕ) : ℚ := ((h : ℚ) - 4) * B.a1 + 4 * B.b1 - 6 * B.massFloor

/-- The host: `[a₀, σ]` without the open donor gap `(b₁, (1 - 4 a₁)/3)` and the open holes
`((1 - U_h)/k, (1 - L_h)/k)` for `4 ≤ h ≤ 8` and `1 ≤ k ≤ 8`. -/
def InHost (B : Box) (x : ℝ) : Prop :=
  (B.a0 : ℝ) ≤ x ∧ x ≤ (cutoff : ℝ) ∧ ¬((B.b1 : ℝ) < x ∧ x < ((1 - 4 * B.a1) / 3 : ℚ)) ∧
    ∀ h ∈ (Finset.Icc 4 8 : Finset ℕ), ∀ k ∈ (Finset.Icc 1 8 : Finset ℕ),
      ¬((((1 - B.holeUpper h) / k : ℚ) : ℝ) < x ∧ x < ((1 - B.holeLower h) / k : ℚ))

/-- The sign `(-1)^i` of vertex `i`. -/
def sign (i : ℕ) : ℚ := if i % 2 = 0 then 1 else -1

/-- The least scale of seat `m` of vertex `i` over the box at time zero: the least value of
`1/2 - (-1)^i ⌊i/2⌋ β + m a`. -/
def seatLo (B : Box) (i : ℕ) (m : ℤ) : ℚ :=
  1 / 2 + min (m * B.a0) (m * B.a1) -
    max (sign i * (i / 2 : ℕ) * B.b0) (sign i * (i / 2 : ℕ) * B.b1)

/-- The largest scale of seat `m` of vertex `i` over the box at time zero. -/
def seatHi (B : Box) (i : ℕ) (m : ℤ) : ℚ :=
  1 / 2 + max (m * B.a0) (m * B.a1) -
    min (sign i * (i / 2 : ℕ) * B.b0) (sign i * (i / 2 : ℕ) * B.b1)

/-- At time `t`, the scales of seat `m` of vertex `i` meet the host. -/
def Permitted (B : Box) (i : ℕ) (m : ℤ) (t : ℝ) : Prop :=
  ∃ x : ℝ, B.InHost x ∧ (B.seatLo i m : ℝ) + sign i * t ≤ x ∧
    x ≤ (B.seatHi i m : ℝ) + sign i * t

/-- At time `t`, seat `m` of vertex `i` starts at most `σ` and seat `m + 1` ends at least
`σ`. -/
def Straddles (B : Box) (i : ℕ) (m : ℤ) (t : ℝ) : Prop :=
  (B.seatLo i m : ℝ) + sign i * t ≤ cutoff ∧ (cutoff : ℝ) ≤ (B.seatHi i (m + 1) : ℝ) + sign i * t

/-- At time `t`, vertex `i` can hold `r` seats: none, or a run of `r` permitted seats whose
top seat straddles `σ`. -/
def Seated (B : Box) (i : ℕ) (t : ℝ) (r : ℕ) : Prop :=
  r = 0 ∨ ∃ m : ℤ, B.Straddles i m t ∧ ∀ j : ℕ, j < r → B.Permitted i (m - j) t

/-- The pair rule: when vertices `2i` and `2i' + 1` with
`0 ≤ i - i' ≤ H` both hold seats, their counts `c, c'` satisfy `c + c' ≤ K_h - 1` for the
least `K_h ≥ 2` with `2σ - (K_h - 1) a₀ + h b₁ < 1`; equivalently,
`2σ - (c + c' - 1) a₀ + h b₁ ≥ 1`. -/
def PairRule (B : Box) (N H : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ i i' : ℕ, i' ≤ i → i ≤ i' + H → 2 * i < N → 2 * i' + 1 < N → 0 < c (2 * i) →
    0 < c (2 * i' + 1) →
      1 ≤ 2 * cutoff - (((c (2 * i) + c (2 * i' + 1) : ℕ) : ℚ) - 1) * B.a0 +
        (i - i' : ℕ) * B.b1

/-- The seat counts `c` of the `N` vertices are possible at time `t`. -/
def Feasible (B : Box) (N H : ℕ) (t : ℝ) (c : ℕ → ℕ) : Prop :=
  (∀ v < N, B.Seated v t (c v)) ∧ B.PairRule N H c

/-- Off finitely many times in `(u, w)`, every possible total is at most `z`. -/
def MaxBelow (B : Box) (N H : ℕ) (u w : ℚ) (z : ℕ) : Prop :=
  {t : ℝ | (u : ℝ) < t ∧ t < w ∧ ∃ c, B.Feasible N H t c ∧ z < ∑ v ∈ Finset.range N, c v}.Finite

/-- Segments from `u` to `a₁`, each given by its end and a bound on the total. -/
def StepBelow (B : Box) (N H : ℕ) : ℚ → List (ℚ × ℕ) → Prop
  | u, [] => u = B.a1
  | u, (w, z) :: rest => u < w ∧ B.MaxBelow N H u w z ∧ B.StepBelow N H w rest

end Box

/-- The integral `∑ z (w - u)` of a step function from `u`. -/
def stepSum : ℚ → List (ℚ × ℕ) → ℚ
  | _, [] => 0
  | u, (w, z) :: rest => z * (w - u) + stepSum w rest

/-- The phase-path bound of the box with `N` vertices and height `H` is below `1/10`: a step
function from `0` to `a₁` bounds the largest total off finitely many times, and its
integral is below `N/10`. -/
def Box.PhaseBelow (B : Box) (N H : ℕ) : Prop :=
  ∃ segs : List (ℚ × ℕ), B.StepBelow N H 0 segs ∧ stepSum 0 segs < N / 10

/-- The wedge: `7/60 ≤ a ≤ 23/196` and some mass `p > c₀` with
`p ≥ (1 - 8a)/6`, `a + 2p ≤ β`, `(1 + 6p)/4 - a ≤ β ≤ (1 - 4a - 6p)/3`, and
`(1 - 6a)/2 ≤ β ≤ (1 - 2a)/5`. -/
def WedgePoint (a β : ℝ) : Prop :=
  7 / 60 ≤ a ∧ a ≤ 23 / 196 ∧ ∃ p : ℝ, (minMass : ℝ) < p ∧ (1 - 8 * a) / 6 ≤ p ∧
    a + 2 * p ≤ β ∧ (1 + 6 * p) / 4 - a ≤ β ∧ β ≤ (1 - 4 * a - 6 * p) / 3 ∧
    (1 - 6 * a) / 2 ≤ β ∧ β ≤ (1 - 2 * a) / 5

end Erdos361.Certificates.Wedge
