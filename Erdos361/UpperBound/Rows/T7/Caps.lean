module

public import Erdos361.UpperBound.Shared.Statements

/-! # The pair caps of rows 4 and 22

Statements of the two pair caps that T7 proves and rows 5, 23 and 24 reuse. A pair of cutoffs
with `Z_Y(u) + Z_Y(v) > Y/2` within the double budget `2(u + v) ≤ 1 + Y` saturates a quotient
of odd order whose half-word has a tail from `u + v - 3Y/2`. The cap therefore holds whenever
that height is at most a tail ceiling `C` whose label programs are checked for least scales
from `a₀`.

- `Cap420`: on multiples of `420` with `P(23/60) > 1/12` and `a ≥ 1/24`, the full-budget cap
  at every actual period. The tail height is at most `1/2 - Y ≤ 11/24`, so the cap has no tail
  gate, and an overrun of the budget is paid at unit cost.
- `CapRamp`: on multiples of `420` that `11` does not divide, at cutoffs `s ∈ [91/240, 27/70]`
  with `P(s) > (4s - 3/5)/11`, the cap with tail ceiling `C` for each class `(C, a₀)` of
  `rampCells`, and for the tiny class `(5/12, 0)`. -/

@[expose] public section

namespace Erdos361.T7

open Shared

/-- **The pair cap at `23/60` on multiples of `420`.** Under `P(23/60) > 1/12` with least scale
`a ≥ 1/24`, every actual period of scale `Y` has `Z_Y(u) + Z_Y(v) ≤ Y/2 + (u + v - (1+Y)/2)₊`
for all cutoffs `u, v ≥ 0`. -/
def Cap420 : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 12 < P (23 / 60) → 1 / 24 ≤ a →
    IsActualPeriod U S y Y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2)

/-- The eight cap classes `(C, a₀)` of the order-11 ramp, with the full budget
`C = 1/2 - 1/32` from `a₀ = 1/32`. -/
noncomputable def rampCells : List (ℝ × ℝ) :=
  [(21 / 50, 1 / 400), (43 / 100, 1 / 200), (87 / 200, 1 / 100), (89 / 200, 3 / 200),
    (9 / 20, 1 / 50), (23 / 50, 1 / 40), (93 / 200, 3 / 100), (15 / 32, 1 / 32)]

/-- **The uniform order-11 pair cap.** On multiples of `420` that `11` does not divide, at a
cutoff `s ∈ [91/240, 27/70]` with `P(s) > (4s - 3/5)/11`, take a class `(C, a₀)` of `rampCells`
or the tiny class `(5/12, 0)` with `a₀ ≤ a`. Then every actual period of scale `Y` has
`Z_Y(u) + Z_Y(v) ≤ Y/2` for all cutoffs `u, v ≥ 0` with `2(u + v) ≤ 1 + Y` and
`u + v - 3Y/2 ≤ C`. -/
def CapRamp : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s C a₀ : ℝ) (y : ℕ → ℕ) (Y : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    (4 * s - 3 / 5) / 11 < P s → ((C, a₀) ∈ rampCells ∨ (C = 5 / 12 ∧ a₀ = 0)) → a₀ ≤ a →
    IsActualPeriod U S y Y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y →
      u + v - 3 * Y / 2 ≤ C → windowMass P Y u + windowMass P Y v ≤ Y / 2

end Erdos361.T7
