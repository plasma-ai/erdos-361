module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 18 on `[2/5, 5/12]` at small minima

On multiples of
210 with `s ∈ [2/5, 5/12]` and a least positive member of scale `0 < a ≤ s/4`, that member is an
actual period of scale `a`. Put `k = ⌊s/a⌋ ≥ 4`, `r = s - k a` and `δ = r/4`. The `k` windows of
length `a` through `s - δ, s - δ - a, …` pair in reverse at total cutoff `T = s + a + r/2`. Since
`a + r < 2s/(k + 1) ≤ 2s/5 ≤ 1 - 2s`, the pair meets `2T ≤ 1 + a`, and `T - 3a/2 ≤ s` as
`r < a`. The lowest cutoff `a + 3r/4` is positive. If `P(s) > s/4`, the half-pair bound of row 18
(`T3.quarterPairCap_le`) caps every pair at `a/2`, so `P(s) ≤ k a/4 + δ = s/4`, a contradiction.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **Row 18 at small minima.** On multiples of 210 with `s ∈ [2/5, 5/12]`, a standing profile
of scale `0 < a ≤ s/4` has `P(s) ≤ s/4`. -/
theorem profile_le_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 5 / 12) (ha : 0 < a) (has : a ≤ s / 4) : P s ≤ s / 4 := by
  by_contra! hR
  -- The number of whole periods below `s` and the remainder `r ∈ [0, a)`.
  set k := ⌊s / a⌋₊
  set r := s - k * a with hr
  have hs0 : 0 ≤ s := by linarith
  have hka : (k : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs0 ha.le))
  have hkr : s < (k + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hr0 : 0 ≤ r := by linarith
  have hra : r < a := by linarith
  have hk4 : (4 : ℝ) ≤ k := by
    have h : (4 : ℝ) ≤ s / a := by rw [le_div_iff₀ ha]; linarith
    exact_mod_cast Nat.le_floor (by exact_mod_cast h)
  -- `a + r < 2s/(k + 1) ≤ 2s/5`.
  have hsmall : a + r ≤ 2 * s / 5 := by
    have h₁ : (k + 1) * (a + r) ≤ 2 * s := by nlinarith
    have h₂ : 5 * (a + r) ≤ (k + 1) * (a + r) := by nlinarith
    linarith
  set δ := r / 4 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hx := leastPositive_actualPeriod hP ha
  have hpair : ∀ i < k, windowMass P a (s - δ - i * a) +
      windowMass P a (s - δ - ((k - 1 - i : ℕ) : ℝ) * a) ≤ a / 2 := by
    intro i hi
    have hT := T3.reversePair_sum (a := a) (c := s - δ) hi
    have hpairLe : ∀ u v : ℝ, u ≤ v → u + v = 2 * (s - δ) - ((k : ℝ) - 1) * a →
        s - δ - ((k : ℝ) - 1) * a ≤ u → windowMass P a u + windowMass P a v ≤ a / 2 := by
      intro u v huv hsum hlow
      have hT' : u + v = s + a + r / 2 := by rw [hsum, hδ, hr]; ring
      have hlow' : s - δ - ((k : ℝ) - 1) * a = a + 3 * r / 4 := by rw [hδ, hr]; ring
      exact T3.quarterPairCap_le hP h210 hlo hhi hR hx (by linarith) huv (by linarith)
        (by linarith)
    have hi' : (i : ℝ) ≤ (k : ℝ) - 1 := by
      have : i + 1 ≤ k := hi
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      push_cast at this
      linarith
    have hj' : ((k - 1 - i : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hmi := mul_le_mul_of_nonneg_right hi' ha.le
    have hmj := mul_le_mul_of_nonneg_right hj' ha.le
    rcases le_total ((k - 1 - i : ℕ) : ℝ) (i : ℝ) with hle | hle
    · have hmul := mul_le_mul_of_nonneg_right hle ha.le
      exact hpairLe _ _ (by linarith) hT (by linarith)
    · have hmul := mul_le_mul_of_nonneg_right hle ha.le
      rw [add_comm]
      exact hpairLe _ _ (by linarith) (by linarith) (by linarith)
  have hbound := T3.profile_le_of_reversePairs_trim hP hδ0 (by linarith) hpair
  have : (k : ℝ) * a / 4 + δ = s / 4 := by rw [hδ, hr]; ring
  linarith

end Erdos361.Row18
