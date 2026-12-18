module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 18 at minima up to `s/5`

On multiples of 210 with
`s ∈ [2/5, 4/9]` and a least positive member of scale `0 < a ≤ s/5`, that member is an actual
period of scale `a`, and if `P(s) > s/4` the half-pair bound of row 18
(`T3.quarterPairCap_upper`) caps every pair of windows of length `a` within the two budgets at
`a/2`. Put `k = ⌊s/a⌋ ≥ 5` and `r = s - k a`.

- If `a + r ≤ 1 - 2s`, the `k` reversed windows through `s - r/4` cost `k a/4`, and the trimmed
  width `r/4` makes `s/4`.
- Otherwise `k ≤ 6`, since `s ≤ 4/9`. With `K = k` windows through `τ = min(s, (1 + (2K - 1)a)/4)`
  the top shell `(τ, s]` costs its width or, by reflection in `n - 2x_n`, at most
  `max(s - 1/2 + a, 1/2 - a - τ)`.
- At `K = 5` this leaves `(2 - 3s)/9 < a < (3s - 1)/4`, closed by the staggered five-window
  join: below `a_c = (1 - s)/7`, ten windows with tops `τ - i a/2` count the prefix through
  `τ - a/2` twice; above it, four reversed windows through `(1 + 7a)/4` and the reflected
  shell.

Each case gives `P(s) ≤ s/4`, a contradiction.

`profile_le_lowerFour` covers `s/5 ≤ a ≤ (2 - 3s)/7` on `[5/12, 4/9]` similarly. Here
`3s/14 ≤ (2 - 3s)/7`, with equality at `s = 4/9`: for `a ≤ (1 - s)/6`, four pairs of windows
through `s - i a` and `s - v - (3 - i) a` with `v = (2s - 1/2 - 7a/2)_+`, and the shell
`(s - v, s]` reflected in `n - 2x_n`; for `a ≥ (1 - s)/6`, three reversed windows through
`(1 + 5a)/4` and the reflected shell. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- Under the excess `P(s) > s/4`, two windows of length `a` at the least positive scale with
nonnegative cutoffs within the budgets `2(u + v) ≤ 1 + a` and `u + v - 3a/2 ≤ s` cost at most
`a/2`, in either order. -/
theorem pair_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s u v : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 4 / 9) (hR : s / 4 < P s) (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbud : 2 * (u + v) ≤ 1 + a) (htail : u + v - 3 * a / 2 ≤ s) :
    windowMass P a u + windowMass P a v ≤ a / 2 := by
  have hx := leastPositive_actualPeriod hP ha
  rcases le_total u v with h | h
  · exact T3.quarterPairCap_upper hP h210 hlo hhi hR hx hu h hbud htail
  · rw [add_comm]
    exact T3.quarterPairCap_upper hP h210 hlo hhi hR hx hv h (by linarith) (by linarith)

/-- Under the excess `P(s) > s/4`, the `K` reversed windows through `τ ≤ (K + 1) a` with lowest
cutoff `τ - (K - 1) a ≥ 0`, within the budgets `4τ ≤ 1 + (2K - 1) a` and
`2τ - (K - 1) a - 3a/2 ≤ s`, give `P(τ) ≤ K a/4`. -/
theorem reversed_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s τ : ℝ} {K : ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 4 / 9) (hR : s / 4 < P s) (ha : 0 < a)
    (hτ : τ ≤ (K + 1) * a) (hlow : ((K : ℝ) - 1) * a ≤ τ) (hbud : 4 * τ ≤ 1 + (2 * K - 1) * a)
    (htail : 2 * τ - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ s) : P τ ≤ K * a / 4 := by
  refine T3.profile_le_of_reversePairs hP hτ fun i hi => ?_
  have hT := T3.reversePair_sum (a := a) (c := τ) hi
  have hi' : (i : ℝ) ≤ (K : ℝ) - 1 := by
    have : ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hi
    push_cast at this
    linarith
  have hj' : ((K - 1 - i : ℕ) : ℝ) ≤ (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hmi := mul_le_mul_of_nonneg_right hi' ha.le
  have hmj := mul_le_mul_of_nonneg_right hj' ha.le
  exact pair_le hP h210 hlo hhi hR ha (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Row 18 at minima up to `s/5`.** On multiples of 210 with `s ∈ [2/5, 4/9]`, a standing
profile of scale `0 < a ≤ s/5` has `P(s) ≤ s/4`. -/
theorem profile_le_fifth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 4 / 9) (ha : 0 < a) (has : a ≤ s / 5) : P s ≤ s / 4 := by
  by_contra! hR
  have hpair {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + a)
      (htail : u + v - 3 * a / 2 ≤ s) := pair_le hP h210 hlo hhi hR ha hu hv hbud htail
  have hrev {K : ℕ} {τ : ℝ} (hτ : τ ≤ (K + 1) * a) (hlow : ((K : ℝ) - 1) * a ≤ τ)
      (hbud : 4 * τ ≤ 1 + (2 * K - 1) * a) (htail : 2 * τ - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ s) :=
    reversed_le hP h210 hlo hhi hR ha hτ hlow hbud htail
  have hwidth {z w : ℝ} (h : z ≤ w) := profile_sub_le hP.toIsProfile h
  have hzero {t : ℝ} (ht : t ≤ a) : P t = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale t ht
  -- The number of whole periods below `s` and the remainder `r ∈ [0, a)`.
  set k := ⌊s / a⌋₊
  set r := s - k * a with hr
  have hs0 : 0 ≤ s := by linarith
  have hka : (k : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hs0 ha.le))
  have hkr : s < (k + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hk5 : 5 ≤ k := by
    have h : (5 : ℝ) ≤ s / a := by rw [le_div_iff₀ ha]; linarith
    exact Nat.le_floor (by exact_mod_cast h)
  -- Reversed windows through `s - r/4` when `a + r ≤ 1 - 2s`.
  by_cases hgen : s - ((k : ℝ) - 1) * a ≤ 1 - 2 * s
  · have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have h := hrev (K := k) (τ := s - r / 4) (by linarith) (by nlinarith) (by linarith)
      (by linarith)
    have := hwidth (show s - r / 4 ≤ s by linarith)
    have : (k : ℝ) * a / 4 + r / 4 = s / 4 := by rw [hr]; ring
    linarith
  push Not at hgen
  -- Otherwise `k ≤ 6`, since `s ≤ 4/9`.
  have hk6 : k ≤ 6 := by
    by_contra! h
    have h7 : (7 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr h7) ha.le]
  have hk56 : k = 5 ∨ k = 6 := by omega
  rcases hk56 with hk | hk
  · -- Five windows: `5a ≤ s < 6a`.
    rw [hk] at hka hkr hgen
    push_cast at hka hkr hgen
    by_cases hτ : s ≤ (1 + 9 * a) / 4
    · have := hrev (K := 5) (τ := s) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at this
      linarith
    push Not at hτ
    have h5 := hrev (K := 5) (τ := (1 + 9 * a) / 4) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h5
    -- The raw top shell.
    by_cases hraw : (3 * s - 1) / 4 ≤ a
    · have := hwidth hτ.le
      linarith
    push Not at hraw
    -- The top shell reflected in `n - 2x_n`.
    by_cases hrefl : a ≤ (2 - 3 * s) / 9
    · have hsh := T3.shell_le_of_reflect (s := s) (δ := s - (1 + 9 * a) / 4) 2 hP
        (by linarith) (by linarith)
      rw [sub_sub_cancel] at hsh
      have : max (s - (1 - (2 : ℕ) * a) / 2) ((1 - (2 : ℕ) * a) / 2 - s +
          (s - (1 + 9 * a) / 4)) ≤ s / 4 - 5 * a / 4 := by
        push_cast
        exact max_le (by linarith) (by linarith)
      linarith
    push Not at hrefl
    by_cases hc : a ≤ (1 - s) / 7
    · -- Ten staggered windows with tops `τ - i a/2`, `τ = min(s, (1 + 10a)/4)`.
      set τ := min s ((1 + 10 * a) / 4) with hτdef
      have hτs : τ ≤ s := min_le_left _ _
      have hτb : τ ≤ (1 + 10 * a) / 4 := min_le_right _ _
      have hτ6 : τ ≤ 6 * a := by linarith
      have hτ0 : 9 * a / 2 ≤ τ := by
        rcases min_cases s ((1 + 10 * a) / 4) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hτdef, h] <;>
          linarith
      have hp (j : ℕ) (hj : j ≤ 4) := hpair (u := τ - j * a / 2) (v := τ - (9 - j) * a / 2)
        (by have : (j : ℝ) ≤ 4 := by exact_mod_cast hj
            nlinarith)
        (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            nlinarith)
        (by linarith) (by linarith)
      have h0 := hp 0 (by norm_num)
      have h1 := hp 1 (by norm_num)
      have h2 := hp 2 (by norm_num)
      have h3 := hp 3 (by norm_num)
      have h4 := hp 4 (by norm_num)
      have z₁ := hzero (show τ - 5 * a ≤ a by linarith)
      have z₂ := hzero (show τ - 11 * a / 2 ≤ a by linarith)
      simp only [windowMass] at h0 h1 h2 h3 h4
      push_cast at h0 h1 h2 h3 h4
      ring_nf at h0 h1 h2 h3 h4 z₁ z₂
      -- The windows count the prefix through `τ - a/2` twice and `(τ - a/2, τ]` once.
      have hten : P τ + P (τ - a / 2) ≤ 5 * a / 2 := by
        ring_nf
        linarith
      have hw := hwidth hτs
      have hsh := T3.shell_le_of_reflect (s := s) (δ := s - (τ - a / 2)) 2 hP (by linarith)
        (by linarith)
      rw [sub_sub_cancel] at hsh
      push_cast at hsh
      rcases min_cases s ((1 + 10 * a) / 4) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [← hτdef] at h <;>
        rw [h] at hten hw hsh
      · have : max (s - (1 - 2 * a) / 2) ((1 - 2 * a) / 2 - s + (s - (s - a / 2))) ≤
            s / 2 - 5 * a / 2 := max_le (by linarith) (by linarith)
        linarith
      · have : max (s - (1 - 2 * a) / 2) ((1 - 2 * a) / 2 - s + (s - ((1 + 10 * a) / 4 - a / 2)))
            ≤ s / 2 - 5 * a / 2 - (s - (1 + 10 * a) / 4) := max_le (by linarith) (by linarith)
        linarith
    · -- Four reversed windows through `(1 + 7a)/4` and the reflected shell.
      push Not at hc
      have h4 := hrev (K := 4) (τ := (1 + 7 * a) / 4) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      push_cast at h4
      have hsh := T3.shell_le_of_reflect (s := s) (δ := s - (1 + 7 * a) / 4) 2 hP
        (by linarith) (by linarith)
      rw [sub_sub_cancel] at hsh
      have : max (s - (1 - (2 : ℕ) * a) / 2) ((1 - (2 : ℕ) * a) / 2 - s +
          (s - (1 + 7 * a) / 4)) ≤ s / 4 - a := by
        push_cast
        exact max_le (by linarith) (by linarith)
      linarith
  · -- Six windows: `6a ≤ s < 7a`, so `s > 7/16`.
    rw [hk] at hka hkr hgen
    push_cast at hka hkr hgen
    by_cases hτ : s ≤ (1 + 11 * a) / 4
    · have := hrev (K := 6) (τ := s) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at this
      linarith
    push Not at hτ
    have h6 := hrev (K := 6) (τ := (1 + 11 * a) / 4) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h6
    -- The raw top shell, or its reflection in `n - 2x_n`.
    by_cases hraw : (3 * s - 1) / 5 ≤ a
    · have := hwidth hτ.le
      linarith
    push Not at hraw
    have hsh := T3.shell_le_of_reflect (s := s) (δ := s - (1 + 11 * a) / 4) 2 hP
      (by linarith) (by linarith)
    rw [sub_sub_cancel] at hsh
    have : max (s - (1 - (2 : ℕ) * a) / 2) ((1 - (2 : ℕ) * a) / 2 - s +
        (s - (1 + 11 * a) / 4)) ≤ s / 4 - 6 * a / 4 := by
      push_cast
      exact max_le (by linarith) (by linarith)
    linarith

/-- **Row 18 at minima from `s/5` to `(2 - 3s)/7`**. On multiples of
210 with `s ∈ [5/12, 4/9]`, a standing profile of scale `s/5 ≤ a ≤ (2 - 3s)/7` has
`P(s) ≤ s/4`. -/
theorem profile_le_lowerFour {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (hsa : s / 5 ≤ a) (has : a ≤ (2 - 3 * s) / 7) : P s ≤ s / 4 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hrev {K : ℕ} {τ : ℝ} (hτ : τ ≤ (K + 1) * a) (hlow : ((K : ℝ) - 1) * a ≤ τ)
      (hbud : 4 * τ ≤ 1 + (2 * K - 1) * a) (htail : 2 * τ - ((K : ℝ) - 1) * a - 3 * a / 2 ≤ s) :=
    reversed_le hP h210 (by linarith) hhi hR ha hτ hlow hbud htail
  rcases le_or_gt a ((1 - s) / 6) with hc | hc
  · by_cases hv : 2 * s - 1 / 2 - 7 * a / 2 ≤ 0
    · -- Four reversed windows through `s`.
      have := hrev (K := 4) (τ := s) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
      push_cast at this
      linarith
    push Not at hv
    -- Four pairs through `s - i a` and `s - v - (3 - i) a`, with `v = 2s - 1/2 - 7a/2`.
    set v := 2 * s - 1 / 2 - 7 * a / 2 with hvdef
    have hp (i : ℕ) (hi : i ≤ 3) := pair_le hP h210 (by linarith) hhi hR ha
      (u := s - i * a) (v := s - v - (3 - i) * a)
      (by have : (i : ℝ) ≤ 3 := by exact_mod_cast hi
          nlinarith)
      (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith)
      (by linarith) (by linarith)
    have h0 := hp 0 (by norm_num)
    have h1 := hp 1 (by norm_num)
    have h2 := hp 2 (by norm_num)
    have h3 := hp 3 (by norm_num)
    have z₁ := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (s - 4 * a)
      (by linarith)
    have z₂ := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
      (s - v - 4 * a) (by linarith)
    simp only [windowMass] at h0 h1 h2 h3
    push_cast at h0 h1 h2 h3
    ring_nf at h0 h1 h2 h3 z₁ z₂
    have hfour : P s + P (s - v) ≤ 2 * a := by
      ring_nf
      linarith
    -- The shell `(s - v, s]` reflected in `n - 2x_n`.
    have hsh := T3.shell_le_of_reflect (s := s) (δ := v) 2 hP hv.le (by linarith)
    have : max (s - (1 - (2 : ℕ) * a) / 2) ((1 - (2 : ℕ) * a) / 2 - s + v) ≤
        s / 2 - 2 * a := by
      push_cast
      exact max_le (by linarith) (by linarith)
    linarith
  · -- Three reversed windows through `t = (1 + 5a)/4` and the reflected shell.
    have h3 := hrev (K := 3) (τ := (1 + 5 * a) / 4) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h3
    have hsh := T3.shell_le_of_reflect (s := s) (δ := s - (1 + 5 * a) / 4) 2 hP
      (by linarith) (by linarith)
    rw [sub_sub_cancel] at hsh
    have : max (s - (1 - (2 : ℕ) * a) / 2) ((1 - (2 : ℕ) * a) / 2 - s +
        (s - (1 + 5 * a) / 4)) ≤ s / 4 - 3 * a / 4 := by
      push_cast
      exact max_le (by linarith) (by linarith)
    linarith

end Erdos361.Row18
