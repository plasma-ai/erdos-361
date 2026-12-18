module

public import Erdos361.UpperBound.Rows.T3.PairRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The small-scale bound

At a scale `0 < a ≤ 1/16` the least positive member is an actual period of scale `a`. Put
`k = ⌊s/a⌋`, `r = s - k a`, `g = R(s) - s/4` and `δ = r/4 + g`. The `k` windows of length `a`
through `s - δ, s - δ - a, …` pair in reverse at total cutoff `s + a + r/2 - 2g`, which meets
the three gates of the moving half-pair bound when `g ≥ 0` and `1/8 ≤ 1 - 2s + 4g`. The latter
inequality implies `2s - 9/10 ≤ 4g`. A pair whose lower cutoff is negative carries only its
upper window, at most `a/2` by two slots. Thus `P(s) ≤ k a/4 + δ = s/4 + g = R(s)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T3

open Shared

/-- A window of length `a` through a cutoff `t` with `2t ≤ 1 + a` carries at most `a/2`: by two
slots when `t ≥ 0`, and nothing below the scale. -/
theorem windowMass_le_half {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (ht : 2 * t ≤ 1 + a) :
    windowMass P a t ≤ a / 2 := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · have h₁ := profileZeroBelowScale U S P a hP.toIsProfile hP.scale t (by linarith)
    have h₂ := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t - a) (by linarith)
    rw [windowMass, h₁, h₂]
    linarith
  · have h := twoSlots U S P a _ a hP (leastPositive_actualPeriod hP ha) t t ht0 ht0
      (by linarith)
    linarith

/-- **The small-scale bound.** Given the moving half-pair bound on multiples of `d` with excess
threshold `R`, a standing profile of scale `0 < a ≤ 1/16` and a cutoff `s` in its range with
`0 ≤ s`, `2s ≤ 1`, and `g = R(s) - s/4` satisfying `g ≥ 0` and `1/8 ≤ 1 - 2s + 4g` has
`P(s) ≤ R(s)`. -/
theorem smallTicket {d : ℕ} {sLo sHi : ℝ} {R : ℝ → ℝ} (hcap : MovingPairCap d sLo sHi R)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, d ∣ n) (hlo : sLo ≤ s) (hhi : s ≤ sHi)
    (hs0 : 0 ≤ s) (hs : 2 * s ≤ 1) (ha : 0 < a) (ha16 : a ≤ 1 / 16) (hg : s / 4 ≤ R s)
    (hbud : 1 / 8 ≤ 1 - 2 * s + 4 * (R s - s / 4)) :
    P s ≤ R s := by
  by_contra! hR
  -- The number of whole periods below `s` and the remainder `r ∈ [0, a)`.
  set k := ⌊s / a⌋₊
  set r := s - k * a with hr
  have hka : (k : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs0 ha.le))
  have hkr : s < (k + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hr0 : 0 ≤ r := by linarith
  have hra : r < a := by linarith
  set g := R s - s / 4 with hgdef
  have hg0 : 0 ≤ g := by linarith
  set δ := r / 4 + g with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hpair : ∀ i < k, windowMass P a (s - δ - i * a) +
      windowMass P a (s - δ - ((k - 1 - i : ℕ) : ℝ) * a) ≤ a / 2 := by
    intro i hi
    have hT := reversePair_sum (a := a) (c := s - δ) hi
    -- Order the pair as `u ≤ v`; the two cutoffs differ by a whole number of periods.
    have hpairLe : ∀ u v : ℝ, u ≤ v → u + v = 2 * (s - δ) - ((k : ℝ) - 1) * a →
        v ≤ s - δ → (u < v → u + a ≤ v) → windowMass P a u + windowMass P a v ≤ a / 2 := by
      intro u v huv hsum hv hgap
      have hT' : u + v = s + a + r / 2 - 2 * g := by rw [hsum, hδ, hr]; ring
      rcases lt_or_ge u 0 with hu0 | hu0
      · have hzu : windowMass P a u = 0 := by
          rw [windowMass, profileZeroBelowScale U S P a hP.toIsProfile hP.scale u (by linarith),
            profileZeroBelowScale U S P a hP.toIsProfile hP.scale (u - a) (by linarith)]
          ring
        rw [hzu, zero_add]
        exact windowMass_le_half hP ha (by linarith)
      · refine hcap U S P a _ a s u v hP hd hlo hhi hR (leastPositive_actualPeriod hP ha) hu0 huv
          (by linarith) (by linarith) (by linarith) (fun h => ?_) (fun h => ?_)
        · linarith [hgap h]
        · subst h
          linarith
    have hgap : ∀ p q : ℕ, (p : ℝ) < q → (p : ℝ) * a + a ≤ q * a := by
      intro p q hpq
      have h : (p : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hpq)
      linarith [mul_le_mul_of_nonneg_right h ha.le]
    have hj0 : (0 : ℝ) ≤ ((k - 1 - i : ℕ) : ℝ) * a := by positivity
    have hi0 : (0 : ℝ) ≤ (i : ℝ) * a := by positivity
    rcases le_total ((k - 1 - i : ℕ) : ℝ) (i : ℝ) with hle | hle
    · have hmul := mul_le_mul_of_nonneg_right hle ha.le
      refine hpairLe _ _ (by linarith) hT (by linarith) fun hlt => ?_
      have hlt' : ((k - 1 - i : ℕ) : ℝ) < i := by
        by_contra! h
        rw [le_antisymm h hle] at hlt
        exact lt_irrefl _ hlt
      linarith [hgap _ _ hlt']
    · have hmul := mul_le_mul_of_nonneg_right hle ha.le
      rw [add_comm]
      refine hpairLe _ _ (by linarith) (by linarith) (by linarith) fun hlt => ?_
      have hlt' : (i : ℝ) < ((k - 1 - i : ℕ) : ℝ) := by
        by_contra! h
        rw [le_antisymm h hle] at hlt
        exact lt_irrefl _ hlt
      linarith [hgap _ _ hlt']
  have hbound := profile_le_of_reversePairs_trim hP hδ0 (by linarith) hpair
  have : (k : ℝ) * a / 4 + δ = R s := by rw [hδ, hgdef, hr]; ring
  linarith
