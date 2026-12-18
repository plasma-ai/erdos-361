module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.DefectivePureTriple
import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.General.QuarterBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: the elementary window bounds

On the ramp `s ∈ [61/140, 4/9]` with target `ρ = (5s - 1)/11`,
the pair cap at the least scale and the window bounds give `P(s) ≤ ρ` on
these pieces of `2/25 ≤ a ≤ s/4`:

| Piece | Range of `a` | Bound | Parameters or estimate |
| --- | --- | --- | --- |
| T5 | `[s - 1/4 - ρ, (4s - 1)/9]` | `s - 1/4 - a` | `K = 5` |
| E2 | `[(1 - 4ρ)/7, (ρ + 1/2 - s)/2]` | `max((1 - 7a)/4, s - 1/2 + 2a)` | `(4, 2)` |
| W5 | `[(4s - 1)/9, 4ρ/5]` | `5a/4` | `K = 5` |
| E4 | `[4(s/2 - ρ)/5, 2(ρ - s/2 + 1/4)/3]` | `max(a, s/2 - 1/4 + 3a/2, s/2 - 5a/4)` | `(4, 2)` |
| E5 | `[(1 - 4ρ)/6, (18 - 24s)/77]` | `max((1 - 6a)/4, s - 1/2 + 7a/4)` | `(3, 2)` |
| E3 | `[(24s - 7)/33, ρ]` | `ρ` | four reversed windows |
| QB | `[ρ, s/4)` | `ρ` | quarter bridge with the defective pure triple |

The four-window estimate applies throughout `[(24s - 7)/33, ρ]`. The quarter bridge
stops strictly below `s/4`, where its gate `4a < s` fails. Every gate and every arm of a bound
is affine in `(a, s)` (the defect of QB is affine on each side of its kink), so `linarith`
checks it on each piece. The ranges are written with `ρ` expanded: `s - 1/4 - ρ = (24s - 7)/44`,
`(1 - 4ρ)/7 = (15 - 20s)/77`, `(ρ + 1/2 - s)/2 = (9 - 12s)/44`, `4ρ/5 = (20s - 4)/55`,
`4(s/2 - ρ)/5 = (2s + 4)/55`, `2(ρ - s/2 + 1/4)/3 = (7 - 2s)/66` and
`(1 - 4ρ)/6 = (15 - 20s)/66`.

Each piece takes the full-budget pair cap `WindowPairCap P a` as a hypothesis; `windowPairCap` gives
it under excess for `a ≥ 3/100`. Only the quarter bridge uses the class of the targets, and it
needs no more than multiples of 420. -/

@[expose] public section

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- **T5 (`K = 5`).** With the pair cap at the least scale, five windows
below `τ = (1 + 9a)/4` and the site bound give `P(s) ≤ s - 1/4 - a ≤ ρ` on
`s - 1/4 - ρ ≤ a ≤ (4s - 1)/9`. -/
theorem profile_le_T5 (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (24 * s - 7) / 44 ≤ a)
    (ha₂ : a ≤ (4 * s - 1) / 9) : P s ≤ (5 * s - 1) / 11 := by
  have h := (overlappingWindows hP (by linarith) hcap s 5 (by norm_num) (by linarith)
    (by linarith) ((min_le_right _ _).trans (by push_cast; linarith))).2.1
  rw [min_eq_right (by push_cast; linarith)] at h
  push_cast at h
  linarith

/-- **E2 (`K = 4`, `j = 2`).** With the pair cap at the least scale, four
windows below `τ = (1 + 7a)/4` and the reflection through `n - 2x_n` give
`P(s) ≤ max((1 - 7a)/4, s - 1/2 + 2a) ≤ ρ` on `(1 - 4ρ)/7 ≤ a ≤ (ρ + 1/2 - s)/2`. -/
theorem profile_le_E2 (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (15 - 20 * s) / 77 ≤ a)
    (ha₂ : a ≤ (9 - 12 * s) / 44) : P s ≤ (5 * s - 1) / 11 := by
  have h := (overlappingWindows hP (by linarith) hcap s 4 (by norm_num) (by linarith)
    (by linarith) ((min_le_right _ _).trans (by push_cast; linarith))).2.2 2
  dsimp only at h
  rw [min_eq_right (by push_cast; linarith)] at h
  refine h.trans ?_
  rw [← le_sub_iff_add_le']
  refine max_le ?_ ?_ <;> push_cast <;> linarith

/-- **W5 (`K = 5`).** With the pair cap at the least scale, the five
windows ending at `s` pair in reverse and give `P(s) ≤ 5a/4 ≤ ρ` on
`(4s - 1)/9 ≤ a ≤ 4ρ/5`. -/
theorem profile_le_W5 (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (4 * s - 1) / 9 ≤ a)
    (ha₂ : a ≤ (20 * s - 4) / 55) : P s ≤ (5 * s - 1) / 11 := by
  have h := windowBound hP (by linarith) hcap s 5 (by linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  push_cast at h
  linarith

/-- **E4 (`(K, j) = (4, 2)`).** With the pair cap at the least scale, the
staggered pairs give `P(s) ≤ max(a, s/2 - 1/4 + 3a/2, s/2 - 5a/4) ≤ ρ` on
`4(s/2 - ρ)/5 ≤ a ≤ 2(ρ - s/2 + 1/4)/3`. -/
theorem profile_le_E4 (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (2 * s + 4) / 55 ≤ a)
    (ha₂ : a ≤ (7 - 2 * s) / 66) : P s ≤ (5 * s - 1) / 11 := by
  refine (staggeredWindows hP (by linarith) hcap s 4 2 (by norm_num) (by linarith)
    (by push_cast; linarith)).trans (max_le ?_ (max_le ?_ ?_)) <;> push_cast <;> linarith

/-- **E5 (`K = 3`, `j = 2`).** With the pair cap at the least scale, three
windows below `τ = (1 + 5a)/4` pair at exactly the full budget, and the reflection through
`n - 2x_n` gives `P(s) ≤ max((1 - 6a)/4, s - 1/2 + 7a/4) ≤ ρ` on
`(1 - 4ρ)/6 ≤ a ≤ (18 - 24s)/77`. -/
theorem profile_le_E5 (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₁ : (15 - 20 * s) / 66 ≤ a)
    (ha₂ : a ≤ (18 - 24 * s) / 77) : P s ≤ (5 * s - 1) / 11 := by
  have h := (overlappingWindows hP (by linarith) hcap s 3 (by norm_num) (by linarith)
    (by linarith) ((min_le_right _ _).trans (by push_cast; linarith))).2.2 2
  dsimp only at h
  rw [min_eq_right (by push_cast; linarith)] at h
  refine h.trans ?_
  rw [← le_sub_iff_add_le']
  refine max_le ?_ ?_ <;> push_cast <;> linarith

/-- **E3.** With the pair cap at the least scale, four reversed windows below
`σ = min s ((1 + 7a)/4)` give `P(s) ≤ ρ` on `(24s - 7)/33 ≤ a ≤ ρ`. The range is empty for
`s > 4/9`. -/
theorem profile_le_E3 (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (hs₀ : 61 / 140 ≤ s) (ha₁ : (24 * s - 7) / 33 ≤ a)
    (ha₂ : a ≤ (5 * s - 1) / 11) : P s ≤ (5 * s - 1) / 11 :=
  profile_le_of_fourReversedWindows hP (by linarith) hcap (by linarith) (by linarith)
    (by linarith) (by linarith) ha₂

/-- **QB.** On multiples of 420, with the pair cap at the least scale, the quarter bridge with
the defect `D = (a - 6c)₊/168`, `c = 1 - 4s + 7a`, of the defective pure triple gives
`P(s) ≤ ρ` on `ρ ≤ a < s/4`. The site bound fails here, so the unsaturated case takes the fill
gates. The range is empty for `s ≥ 4/9`. -/
theorem profile_le_QB (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (hs₀ : 61 / 140 ≤ s) (ha₁ : (5 * s - 1) / 11 ≤ a)
    (ha₂ : 4 * a < s) : P s ≤ (5 * s - 1) / 11 := by
  have ha₀ : 0 < a := by linarith
  have hz₁ := leastWindow_one_le_of_defectivePureTriple hP h420 ha₀ (s := s) (by linarith)
    (by linarith)
  have hξ : max 0 (4 * s - 1 - 6 * a) = 4 * s - 1 - 6 * a := max_eq_right (by linarith)
  -- The defect is affine on each side of its kink.
  have hD := max_cases 0 (a - 6 * (1 - 4 * s + 7 * a))
  refine profile_le_of_quarterBridge hP h420 hcap ha₀ (by linarith) ha₂ (by linarith)
    (by linarith) (by linarith) hz₁ (by rw [hξ]; rcases hD with hD | hD <;> linarith [hD.1])
    (Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) <;> rcases hD with hD | hD <;> linarith [hD.1]

end Erdos361.Row24
