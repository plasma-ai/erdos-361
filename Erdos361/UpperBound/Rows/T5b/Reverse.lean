module

public import Erdos361.Certificates.MovingCells.Sound
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A1.ShortPrefix
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Window arrangements at a moving cutoff

Three tools that rows 21 and 26 share. The `K` windows of length `a` through a cutoff `c`
telescope to `P(c)`, so a dual cell over their masses bounds the profile
(`profile_le_of_cell`). Reversed pairs of these windows have a common cutoff sum
`2c - (K - 1) a`, so a pair gate at rate `ρ` bounds the prefix by `K ρ a / 2`
(`profile_le_of_reversePairs`, `reversePairs_of_gate`; the doubled case is
`T3.profile_le_of_reversePairs`). With `u = (1 + a)/2 - s`, the doubled pair at `(s, u)`, the
window at `s - 2a` and the doubled strip `(u, s - a]` leave the short prefix through
`b_* = 1/2 - s - 3a/2` (`shortPrefix_bound`; the case `s = 67/220`, `ρ = 1/6` is
`A1.shortPrefix_bound`).
-/

@[expose] public section

open Filter

namespace Erdos361.T5b

open Shared Certificates.MovingCells

/-- Window masses are nonnegative. -/
theorem windowMass_nonneg {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ windowMass P a t :=
  sub_nonneg.mpr (profile_monotone hP (by linarith))

/-- **A dual cell bounds the profile.** At a point `(s, a)` of a checked cell with `a > 0`, if
the window masses through `s, s - a, …` satisfy every row at the interpolated costs, then
`P(s) ≤ slope * s + intercept`. -/
theorem profile_le_of_cell {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile l S P a) (ha : 0 < a) {c : Cell} (hc : cellOK c = true)
    (hs0 : (c.s0.val : ℝ) ≤ s) (hs1 : s ≤ c.s1.val) (ha0 : (c.a0.val : ℝ) ≤ a)
    (ha1 : a ≤ c.a1.val)
    (hrows : ∀ r ∈ c.rows, ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (s - i * a) ≤
      r.cost (position c.s0.val c.s1.val s) (position c.a0.val c.a1.val a)) :
    P s ≤ c.slope.val * s + c.intercept.val := by
  obtain ⟨hθ₀, hθ₁, hθ⟩ := position_spec hs0 hs1
  obtain ⟨hφ₀, hφ₁, -⟩ := position_spec ha0 ha1
  have h := cell_sound hc hθ₀ hθ₁ hφ₀ hφ₁
    (fun i => windowMass_nonneg hP.toIsProfile ha.le (s - i * a)) hrows
  rw [hθ, T3.sum_windowMass_range] at h
  have hreach := cellOK_reach hc
  have hzero : P (s - c.bins * a) = 0 := profileZeroBelowScale l S P a hP.toIsProfile hP.scale _
    (by nlinarith [mul_le_mul_of_nonneg_left ha0 (show (0 : ℝ) ≤ c.bins + 1 by positivity)])
  linarith

/-- **Reversed windows at a rate.** At a positive scale `a` with `c ≤ (K + 1) a`, if every
reversed pair of windows through `c - i a` and `c - (K - 1 - i) a` has total mass at most `ρ a`,
the prefix through `c` has mass at most `K ρ a / 2`. -/
theorem profile_le_of_reversePairs {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c ρ : ℝ} {K : ℕ} (hP : StandingProfile l S P a) (hc : c ≤ (K + 1) * a)
    (hpair : ∀ i < K, windowMass P a (c - i * a) +
      windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) ≤ ρ * a) :
    P c ≤ K * ρ * a / 2 := by
  have hzero : P (c - K * a) = 0 :=
    profileZeroBelowScale l S P a hP.toIsProfile hP.scale _ (by linarith)
  have hsum := T3.sum_windowMass_range P a c K
  rw [hzero, sub_zero] at hsum
  have hrev : ∑ i ∈ Finset.range K, windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) =
      ∑ i ∈ Finset.range K, windowMass P a (c - i * a) :=
    Finset.sum_range_reflect (fun i : ℕ => windowMass P a (c - i * a)) K
  have hle := Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  linarith

/-- **A pair gate pays for the reversed windows.** If a gate bounds `z(t) + z(v) ≤ ρ a` for
all cutoffs `0 ≤ t, v ≤ c` whose sum satisfies `Q`, and the reversed sum `2c - (K - 1) a`
satisfies `Q` with `(K - 1) a ≤ c`, then every reversed pair is bounded. -/
theorem reversePairs_of_gate {P : ℝ → ℝ} {a c ρ : ℝ} {K : ℕ} {Q : ℝ → Prop} (ha : 0 ≤ a)
    (hK : ((K : ℝ) - 1) * a ≤ c) (hQ : Q (2 * c - ((K : ℝ) - 1) * a))
    (hgate : ∀ t v : ℝ, 0 ≤ t → 0 ≤ v → t ≤ c → v ≤ c → Q (t + v) →
      windowMass P a t + windowMass P a v ≤ ρ * a) :
    ∀ i < K, windowMass P a (c - i * a) +
      windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) ≤ ρ * a := by
  intro i hi
  have hc : ((K - 1 - i : ℕ) : ℝ) = (K : ℝ) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hri0 : 0 ≤ ((K - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hi1 : (i : ℝ) ≤ (K : ℝ) - 1 := by
    have : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
    linarith
  have hri1 : ((K - 1 - i : ℕ) : ℝ) ≤ (K : ℝ) - 1 := by linarith
  refine hgate _ _ (by nlinarith [mul_le_mul_of_nonneg_right hi1 ha])
    (by nlinarith [mul_le_mul_of_nonneg_right hri1 ha]) (by nlinarith [mul_nonneg hi0 ha])
    (by nlinarith [mul_nonneg hri0 ha]) ?_
  rwa [show c - i * a + (c - ((K - 1 - i : ℕ) : ℝ) * a) = 2 * c - ((K : ℝ) - 1) * a by
    rw [hc]; ring]

/-- **Reversed windows with a trimmed top.** If the reversed windows through `s - δ` are
bounded at rate `ρ` and `s - δ ≤ (K + 1) a`, the prefix through `s` has mass at most
`K ρ a / 2 + δ`. -/
theorem profile_le_of_reversePairs_trim {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s δ ρ : ℝ} {K : ℕ} (hP : StandingProfile l S P a) (hδ : 0 ≤ δ)
    (hc : s - δ ≤ (K + 1) * a)
    (hpair : ∀ i < K, windowMass P a (s - δ - i * a) +
      windowMass P a (s - δ - ((K - 1 - i : ℕ) : ℝ) * a) ≤ ρ * a) :
    P s ≤ K * ρ * a / 2 + δ := by
  have h₁ := profile_le_of_reversePairs hP hc hpair
  have h₂ := profile_sub_le hP.toIsProfile (by linarith : s - δ ≤ s)
  linarith

/-- **The short prefix.** With `u = (1 + a)/2 - s ≥ 0` and `1 + 3a ≤ 4s`, the doubled pair at
`(s, u)`, a window at `s - 2a` of mass at most `ρ a` and the doubled strip `(u, s - a]` give
`P(s) ≤ s - 1/4 - (1/4 - ρ) a + P(1/2 - s - 3a/2)`. -/
theorem shortPrefix_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s ρ : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hu : s ≤ (1 + a) / 2)
    (hs : 1 + 3 * a ≤ 4 * s)
    (hdp : windowMass P a s + windowMass P a ((1 + a) / 2 - s) ≤ a / 2)
    (hsix : windowMass P a (s - 2 * a) ≤ ρ * a) :
    P s ≤ s - 1 / 4 - (1 / 4 - ρ) * a + P (1 / 2 - s - 3 * a / 2) := by
  have hstrip := A1.strip hP (t := s - a) (u := (1 + a) / 2 - s) (by linarith) (by linarith)
  rw [max_eq_right (by linarith)] at hstrip
  have hmono := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP ha)).1
    (show (1 + a) / 2 - s - a ≤ s - 2 * a by linarith)
  unfold windowMass at hdp hmono hsix
  rw [show (1 + a) / 2 - s - a - a = 1 / 2 - s - 3 * a / 2 by ring] at hmono
  linarith

end Erdos361.T5b
