module

public import Erdos361.Certificates.Wedge.Phase

/-!
# Labeled phase paths

The seats of the vertices carry labels modulo `m`. This covers the ternary path
for donors of type `(3, 1)` and the parity path for donors of type `(2, 1)` at the join.

A path has `N` vertices. At the parameter `θ ∈ [0, 1]`, seat `i ∈ ℤ` of vertex `v` has the
scale `1/2 - s_v ⌊v/2⌋ β + (s_v θ + i) a`, where `s_v = (-1)^v`, and for starts of label `η`
the label `-s_v ⌊v/2⌋ f + s_v η + i e` modulo `m`, where `e` and `f` are the labels of the
least member `x_n` and of the donor's top `β_n`. The host of a label is `[a₀, σ]` without
the open holes the path assigns to it on a box `[a₀, a₁] × [b₀, b₁]` of `(a, β)`. A vertex
holds a run of `c` seats if the top one straddles `σ` and all `c` lie in the hosts of their
labels; vertices next to each other never both hold seats (the pair rule).
`Path.Below` states that a step function in `θ` for each start label bounds the largest
total off its cuts, uniformly on the box, with `a₁ ∑_η ∫₀¹ < T N m`.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

open Wedge

/-- The sign `(-1)^v` of vertex `v`. -/
def sign (v : ℕ) : ℤ := if v % 2 = 0 then 1 else -1

/-- The scale `1/2 - s_v ⌊v/2⌋ β + (s_v θ + i) a` of seat `i` of vertex `v` at the
parameter `θ`. -/
noncomputable def seat (a β θ : ℝ) (v : ℕ) (i : ℤ) : ℝ :=
  1 / 2 - sign v * (v / 2 : ℕ) * β + (sign v * θ + i) * a

/-- A labeled phase path. -/
structure Path where
  /-- The number `m` of labels. -/
  labels : ℕ
  /-- The number `N` of vertices. -/
  size : ℕ
  /-- The label `e` of the least member `x_n`. -/
  step : ℤ
  /-- The label `f` of the donor's top `β_n`. -/
  shift : ℤ
  /-- The cutoff `σ`. -/
  cutoff : ℚ
  /-- The holes `(l, r)` of each label on a box, by code; `none` if the code is not a hole
  of the label. -/
  hole : Box → ℕ → ℕ → Option (ℚ × ℚ)

namespace Path

/-- The label `-s_v ⌊v/2⌋ f + s_v η + i e` modulo `m` of seat `i` of vertex `v` for starts of
label `η`. -/
def label (Φ : Path) (η v : ℕ) (i : ℤ) : ℕ :=
  ((-(sign v * (v / 2 : ℕ)) * Φ.shift + sign v * η + i * Φ.step) % Φ.labels).toNat

/-- The host of label `χ` on the box: `[a₀, σ]` without the open holes of `χ`. -/
def InHost (Φ : Path) (B : Box) (χ : ℕ) (x : ℝ) : Prop :=
  (B.a0 : ℝ) ≤ x ∧ x ≤ (Φ.cutoff : ℝ) ∧
    ∀ (c : ℕ) (l r : ℚ), Φ.hole B χ c = some (l, r) → ¬((l : ℝ) < x ∧ x < r)

/-- The seat counts `c` are possible at `(a, β)` and the parameter `θ` for starts of label
`η`: an occupied vertex has a top seat straddling `σ` with its run in the hosts of its
labels, and no two neighbours are occupied. -/
def Feasible (Φ : Path) (B : Box) (a β θ : ℝ) (η : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ v < Φ.size, c v = 0 ∨ ∃ i : ℤ, seat a β θ v i ≤ Φ.cutoff ∧
    (Φ.cutoff : ℝ) ≤ seat a β θ v (i + 1) ∧
      ∀ j < c v, Φ.InHost B (Φ.label η v (i - j)) (seat a β θ v (i - j))) ∧
  ∀ v, v + 1 < Φ.size → c v = 0 ∨ c (v + 1) = 0

/-- Segments from `u` to `1`, each given by its end and a bound on every possible total at
the parameters inside it. -/
def StepBelow (Φ : Path) (B : Box) (a β : ℝ) (η : ℕ) : ℚ → List (ℚ × ℕ) → Prop
  | u, [] => u = 1
  | u, (w, z) :: rest => u < w ∧
      (∀ θ : ℝ, (u : ℝ) < θ → θ < w → ∀ c, Φ.Feasible B a β θ η c →
        ∑ v ∈ Finset.range Φ.size, c v ≤ z) ∧
      Φ.StepBelow B a β η w rest

/-- The phase-path bound of the box is below `T`: for each start label, one step function
bounds the totals at every `(a, β)` of the box, and `a₁ ∑_η ∫₀¹ < T N m`. -/
def Below (Φ : Path) (B : Box) (T : ℚ) : Prop :=
  ∃ segs : ℕ → List (ℚ × ℕ), (∀ η < Φ.labels, ∀ a β : ℝ, (B.a0 : ℝ) ≤ a → a ≤ B.a1 →
    (B.b0 : ℝ) ≤ β → β ≤ B.b1 → Φ.StepBelow B a β η 0 (segs η)) ∧
    B.a1 * ∑ η ∈ Finset.range Φ.labels, stepSum 0 (segs η) < T * Φ.size * Φ.labels

end Path

end Erdos361.Certificates.Cert11A
