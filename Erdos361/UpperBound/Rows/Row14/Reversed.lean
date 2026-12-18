module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reversed windows for row 14

On multiples of 30 with `s ∈ [2/5, 11/24]` and a least positive member of scale `a > 0`, that
member is an actual period of scale `a`. Take the `K` windows of length `a` through
`τ, τ - a, …` for a cutoff `τ ≤ s`. If `τ ≤ (K + 1) a`, they cover the prefix through `τ`, and
reversed partners have total cutoff `T = 2τ - (K - 1) a`. When `2T ≤ 1 + a` and
`T - 3a/2 ≤ 9/20`, the half-pair bound `T3.pairCap_le` caps each pair at `a/2`: its zero gate
`2u - a ≤ s` holds because distinct partners differ by a whole period and `T ≤ τ + 2a`, and a
partner below zero carries nothing. So `P(τ) ≤ K a/4` whenever `P(s) > (3s - 1/2)/7`. The
shell `(τ, s]` costs at most its width, or at most `max(s - c, c - τ)` with `c = (1 - j a)/2`
by reflection in `n - j x_n`.

The small-scale bound (`T3.smallTicket`) covers `0 < a ≤ 1/16` on the whole row. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared

/-- **Reversed windows on row 14.** On multiples of 30 with `s ∈ [2/5, 11/24]` and
`P(s) > (3s - 1/2)/7`, a standing profile of scale `a > 0` and `K` windows through a cutoff
`τ ≤ s` with `τ ≤ (K + 1) a`, whose partner sum `T = 2τ - (K - 1) a` satisfies `2T ≤ 1 + a` and
`T - 3a/2 ≤ 9/20`, have `P(τ) ≤ K a/4`. -/
theorem prefix_le_reversed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s τ : ℝ} (K : ℕ) (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (ha : 0 < a) (hR : (3 * s - 1 / 2) / 7 < P s)
    (hτ : τ ≤ s) (hK : τ ≤ (K + 1) * a) (hbud : 2 * (2 * τ - ((K : ℝ) - 1) * a) ≤ 1 + a)
    (htail : 2 * τ - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ 9 / 20) :
    P τ ≤ K * a / 4 := by
  have hx := leastPositive_actualPeriod hP ha
  have hpair : ∀ i < K, windowMass P a (τ - i * a) +
      windowMass P a (τ - ((K - 1 - i : ℕ) : ℝ) * a) ≤ a / 2 := by
    intro i hi
    have hT := T3.reversePair_sum (a := a) (c := τ) hi
    -- Order the pair as `u ≤ v`; distinct cutoffs differ by a whole number of periods.
    have hpairLe : ∀ u v : ℝ, u ≤ v → u + v = 2 * (τ) - ((K : ℝ) - 1) * a →
        v ≤ τ → (u < v → u + a ≤ v) → windowMass P a u + windowMass P a v ≤ a / 2 := by
      intro u v huv hsum hv hgap
      rcases lt_or_ge u 0 with hu0 | hu0
      · have hzu : windowMass P a u = 0 := by
          rw [windowMass, profileZeroBelowScale U S P a hP.toIsProfile hP.scale u (by linarith),
            profileZeroBelowScale U S P a hP.toIsProfile hP.scale (u - a) (by linarith)]
          ring
        rw [hzu, zero_add]
        exact T3.windowMass_le_half hP ha (by linarith)
      · exact T3.pairCap_le hP h30 hlo hhi hR hx hu0 huv (by linarith) (by linarith)
          fun h => by linarith [hgap h]
    have hgap : ∀ p q : ℕ, (p : ℝ) < q → (p : ℝ) * a + a ≤ q * a := by
      intro p q hpq
      have h : (p : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hpq)
      linarith [mul_le_mul_of_nonneg_right h ha.le]
    have hj0 : (0 : ℝ) ≤ ((K - 1 - i : ℕ) : ℝ) * a := by positivity
    have hi0 : (0 : ℝ) ≤ (i : ℝ) * a := by positivity
    rcases le_total ((K - 1 - i : ℕ) : ℝ) (i : ℝ) with hle | hle
    · have hmul := mul_le_mul_of_nonneg_right hle ha.le
      refine hpairLe _ _ (by linarith) hT (by linarith) fun hlt => ?_
      have hlt' : ((K - 1 - i : ℕ) : ℝ) < i := by
        by_contra! h
        rw [le_antisymm h hle] at hlt
        exact lt_irrefl _ hlt
      linarith [hgap _ _ hlt']
    · have hmul := mul_le_mul_of_nonneg_right hle ha.le
      rw [add_comm]
      refine hpairLe _ _ (by linarith) (by linarith) (by linarith) fun hlt => ?_
      have hlt' : (i : ℝ) < ((K - 1 - i : ℕ) : ℝ) := by
        by_contra! h
        rw [le_antisymm h hle] at hlt
        exact lt_irrefl _ hlt
      linarith [hgap _ _ hlt']
  exact T3.profile_le_of_reversePairs hP hK hpair

/-- **Reversed windows and a trimmed shell.** On multiples of 30 with `s ∈ [2/5, 11/24]`, a
standing profile of scale `a > 0`, a trim `δ ≥ 0` and `K` windows through `s - δ` meeting the gates
of `prefix_le_reversed`, with `K a/4 + δ ≤ (3s - 1/2)/7`, has `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_reversed {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s δ : ℝ} (K : ℕ) (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hK : s - δ ≤ (K + 1) * a) (hbud : 2 * (2 * (s - δ) - ((K : ℝ) - 1) * a) ≤ 1 + a)
    (htail : 2 * (s - δ) - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ 9 / 20)
    (hgoal : K * a / 4 + δ ≤ (3 * s - 1 / 2) / 7) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  by_contra! hR
  have h₁ := prefix_le_reversed K hP h30 hlo hhi ha hR (by linarith) hK hbud htail
  have h₂ := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  linarith

/-- **Reversed windows and a reflected shell.** On multiples of 30 with `s ∈ [2/5, 11/24]`, a
standing profile of scale `a > 0` and `K` windows through `0 < τ ≤ s` meeting the gates of
`prefix_le_reversed`, with `K a/4 + max(s - c, c - τ) ≤ (3s - 1/2)/7` for `c = (1 - j a)/2`, has
`P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_reversedReflect {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s τ : ℝ} (K j : ℕ) (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (ha : 0 < a) (hτ0 : 0 < τ) (hτ : τ ≤ s)
    (hK : τ ≤ (K + 1) * a) (hbud : 2 * (2 * τ - ((K : ℝ) - 1) * a) ≤ 1 + a)
    (htail : 2 * τ - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ 9 / 20)
    (hgoal₁ : K * a / 4 + (s - (1 - j * a) / 2) ≤ (3 * s - 1 / 2) / 7)
    (hgoal₂ : K * a / 4 + ((1 - j * a) / 2 - τ) ≤ (3 * s - 1 / 2) / 7) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  by_contra! hR
  have h₁ := prefix_le_reversed K hP h30 hlo hhi ha hR hτ hK hbud htail
  have h₂ := T3.shell_le_of_reflect j hP (s := s) (δ := s - τ) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h₂
  have h₃ : max (s - (1 - j * a) / 2) ((1 - j * a) / 2 - s + (s - τ)) ≤
      (3 * s - 1 / 2) / 7 - K * a / 4 := max_le (by linarith) (by linarith)
  linarith

/-- **The small-scale bound on row 14.** On multiples of 30 with `s ∈ [2/5, 11/24]`, a standing
profile of scale `0 < a ≤ 1/16` has `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_ticket {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (ha : 0 < a) (ha16 : a ≤ 1 / 16) : P s ≤ (3 * s - 1 / 2) / 7 :=
  T3.smallTicket T3.movingPairCap_thirty hP h30 hlo hhi (by linarith) (by linarith) ha ha16
    (by linarith) (by linarith)

end Erdos361.Row14
