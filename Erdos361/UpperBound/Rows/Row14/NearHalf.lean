module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row14.Reversed
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.MixedTriple
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 14 near one half

On multiples of 30 with
`s ∈ [4/9, 11/24]`, write `R = (3s - 1/2)/7`.

- `1/16 ≤ a ≤ 1/9` (`Row14.profile_le_intermediate`): reversed windows through
  `τ ≤ min(s, (k + 1) a, (1 + (2k - 1) a)/4, 9/40 + (2k + 1) a/4)` with the shell above `τ`
  bounded by its width or by reflection about `(1 - j a)/2`, and the central argument
  (`Row14.profile_le_central`) on the region left over. The split tree has eleven leaves, each
  proved by `linarith`.
- `1/9 ≤ a ≤ R` (`Row14.profile_le_thirdPeriod`): the pure triple at period `3x`.
- `a ≥ 1/7` and `2a/3 ≤ R` (`Row14.profile_le_doublePeriod`): the pure triple at period `2x`
  at `(1 + 2a)/3`.

The ranges `0 < a ≤ 1/16` are the small-scale bound (`Row14.profile_le_ticket`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared

/-- A multiple `k x_n` of the least positive member is an actual period of scale `k a`. -/
theorem mulLeast_actualPeriod {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (k : ℕ) (hk : 0 < k) :
    IsActualPeriod U S (fun n => k * leastPositive (S n)) (k * a) := by
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨hx.mem.mono fun n hn => ?_, ?_, by positivity⟩
  · simpa using (S n).nsmul_mem hn k
  · simpa only [Nat.cast_mul, mul_div_assoc] using
      (tendsto_const_nhds (x := (k : ℝ))).mul hP.scale

/-- **The central bound**. On multiples of 30 with `s ∈ [2/5, 11/24]`, put `p = (1 + a)/2 - s`
and `b = p + 2a`. When `4a < s`, `5s - 1 - 13a ≤ 0`, `7a ≤ 4s - 1` and
`2a + (p - a) + (1/3 - b) ≤ 2R`, the mixed triple `(s, s, s - 3a)` carries at most `a`, the
half pairs `(p + a, s - a)` and `(s - 2a, b)` at most `a/2` each, the prefix through `p` at
most `(p - a)₊`, and the shell `(b, s - a]` at most `max(1/3 - b, s - a - 1/3)` by threefold
sums. Then `2P(s) ≤ 2a + (p - a)₊ + max(1/3 - b, s - a - 1/3)`. These constraints imply
`s ≤ 5a` and `3s - 3a ≤ 1 + a`, and that the other three affine pieces of the bound are at
most `2R`. -/
theorem profile_le_central {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (h₁ : 4 * a < s) (h₂ : 5 * s - 1 - 13 * a ≤ 0)
    (h₃ : 7 * a ≤ 4 * s - 1)
    (hf : 2 * a + ((1 + a) / 2 - s - a) + (1 / 3 - ((1 + a) / 2 - s + 2 * a)) ≤
      2 * ((3 * s - 1 / 2) / 7)) :
    P s ≤ (3 * s - 1 / 2) / 7 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  have hz (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  -- The mixed triple `(s, s, s - 3a)`.
  have hmix : 2 * windowMass P a s + windowMass P a (s - 3 * a) ≤ a := by
    have h := T3.mixedTriple_le_of_index (d := 30) (m := 7) (by norm_num) (by norm_num)
      (fun e he hed he4 => T3.seven_le_of_not_dvd_30 he hed he4) hP h30 ha (t := s) (k := 3)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    have h0 : max 0 (5 * s - 1 - 3 * (((3 : ℕ) : ℝ) * a) - 4 * a) = 0 :=
      max_eq_left (by push_cast; linarith)
    rw [h0, zero_div, add_zero] at h
    push_cast at h
    exact h
  -- The two half pairs of total cutoff `(1 + a)/2`.
  have hp₁ := T3.pairCap_le hP h30 hlo hhi hR hx (u := (1 + a) / 2 - s + a) (v := s - a)
    (by linarith) (by linarith) (by linarith) (by linarith) fun _ => by linarith
  have hp₂ : windowMass P a (s - 2 * a) + windowMass P a ((1 + a) / 2 - s + 2 * a) ≤ a / 2 := by
    rcases le_total (s - 2 * a) ((1 + a) / 2 - s + 2 * a) with h | h
    · exact T3.pairCap_le hP h30 hlo hhi hR hx (by linarith) h (by linarith) (by linarith)
        fun _ => by linarith
    · rw [add_comm]
      exact T3.pairCap_le hP h30 hlo hhi hR hx (by linarith) h (by linarith) (by linarith)
        fun _ => by linarith
  -- The shell `(b, s - a]` by threefold sums, and the prefix through `p`.
  have hE := T3.hull_le hP hx.mem hP.scale 3 0 (by norm_num)
    (show (1 + a) / 2 - s + 2 * a ≤ s - a by linarith) (by norm_num)
  rw [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at hE
  have hpp : P ((1 + a) / 2 - s) ≤ max 0 ((1 + a) / 2 - s - a) := by
    rcases le_total ((1 + a) / 2 - s) a with h | h
    · rw [hz _ h]
      exact le_max_left _ _
    · have := profile_sub_le hP.toIsProfile h
      rw [hz a le_rfl] at this
      linarith [le_max_right 0 ((1 + a) / 2 - s - a)]
  -- Expand the six windows.
  have e₀ : windowMass P a s = P s - P (s - a) := rfl
  have e₃ : windowMass P a (s - 3 * a) = P (s - 3 * a) := by
    rw [windowMass, show s - 3 * a - a = s - 4 * a by ring, hz (s - 4 * a) (by linarith), sub_zero]
  have e₁ : windowMass P a (s - a) = P (s - a) - P (s - 2 * a) := by
    rw [windowMass, show s - a - a = s - 2 * a by ring]
  have e₂ : windowMass P a (s - 2 * a) = P (s - 2 * a) - P (s - 3 * a) := by
    rw [windowMass, show s - 2 * a - a = s - 3 * a by ring]
  have eb₁ : windowMass P a ((1 + a) / 2 - s + a) = P ((1 + a) / 2 - s + a) - P ((1 + a) / 2 - s) :=
    by rw [windowMass, show (1 + a) / 2 - s + a - a = (1 + a) / 2 - s by ring]
  have eb₂ : windowMass P a ((1 + a) / 2 - s + 2 * a) =
      P ((1 + a) / 2 - s + 2 * a) - P ((1 + a) / 2 - s + a) := by
    rw [windowMass, show (1 + a) / 2 - s + 2 * a - a = (1 + a) / 2 - s + a by ring]
  rw [e₀, e₃] at hmix
  rw [eb₁, e₁] at hp₁
  rw [e₂, eb₂] at hp₂
  rcases max_cases 0 ((1 + a) / 2 - s - a) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rcases max_cases (1 / 3 - ((1 + a) / 2 - s + 2 * a)) (s - a - 1 / 3) with ⟨h', -⟩ | ⟨h', -⟩ <;>
    rw [h] at hpp <;> rw [h'] at hE <;> linarith

/-- **Period `3x`**. On multiples of 30 with `s ≤ 11/24` and `1/9 ≤ a ≤ (3s - 1/2)/7`, the
pure triple at period `3x` and cutoff `1/3 + a` gives `P(1/3 + a) ≤ a`, so
`P(s) ≤ max(a, s - 1/3) ≤ (3s - 1/2)/7`. -/
theorem profile_le_thirdPeriod {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hhi : s ≤ 11 / 24)
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ (3 * s - 1 / 2) / 7) : P s ≤ (3 * s - 1 / 2) / 7 := by
  have ha : 0 < a := by linarith
  have hy := mulLeast_actualPeriod hP ha 3 (by norm_num)
  rw [Nat.cast_ofNat] at hy
  have h := T3.pureTriple (d := 30) (by norm_num) U S P a _ (3 * a) (1 / 3 + a) hP h30 hy
    (by linarith) (by linarith) (by linarith)
  rw [windowMass,
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale (1 / 3 + a - 3 * a) (by linarith),
    sub_zero] at h
  rcases le_total s (1 / 3 + a) with hs | hs
  · have := profile_monotone hP.toIsProfile hs
    linarith
  · have := profile_sub_le hP.toIsProfile hs
    linarith

/-- **Period `2x`**. On multiples of 30 with `s ≤ 11/24`, `a ≥ 1/7` and `2a/3 ≤ (3s - 1/2)/7`,
the pure triple at period `2x` and cutoff `t = (1 + 2a)/3` gives `P(t) ≤ 2a/3`, so
`P(s) ≤ max(2a/3, s - 1/3) ≤ (3s - 1/2)/7`. -/
theorem profile_le_doublePeriod {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hhi : s ≤ 11 / 24)
    (ha₁ : 1 / 7 ≤ a) (ha₂ : 2 * a / 3 ≤ (3 * s - 1 / 2) / 7) : P s ≤ (3 * s - 1 / 2) / 7 := by
  have ha : 0 < a := by linarith
  have hy := mulLeast_actualPeriod hP ha 2 (by norm_num)
  rw [Nat.cast_ofNat] at hy
  have h := T3.pureTriple (d := 30) (by norm_num) U S P a _ (2 * a) ((1 + 2 * a) / 3) hP h30 hy
    (by linarith) (by linarith) (by linarith)
  rw [windowMass, profileZeroBelowScale U S P a hP.toIsProfile hP.scale
    ((1 + 2 * a) / 3 - 2 * a) (by linarith), sub_zero] at h
  rcases le_total s ((1 + 2 * a) / 3) with hs | hs
  · have := profile_monotone hP.toIsProfile hs
    linarith
  · have := profile_sub_le hP.toIsProfile hs
    linarith

/-- **Row 14 at intermediate minima**. On multiples of 30 with
`s ∈ [4/9, 11/24]` and `1/16 ≤ a ≤ 1/9`, a standing profile has `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_intermediate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hlo : 4 / 9 ≤ s)
    (hhi : s ≤ 11 / 24) (ha₁ : 1 / 16 ≤ a) (ha₂ : a ≤ 1 / 9) : P s ≤ (3 * s - 1 / 2) / 7 := by
  have hlo' : 2 / 5 ≤ s := by linarith
  have ha : 0 < a := by linarith
  rcases le_total 0 (s - 4 * a - 1 / 1000) with h | h
  · rcases le_total 0 (-s + 5 * a) with h | h
    · rcases le_total 0 (-3 * s + 4 * a + 1) with h | h
      · rcases le_total 0 (-5 * s + 13 * a + 1) with h | h
        · rcases le_total 0 (3 / 7 * s + 1 / 2 * a - 5 / 21) with h | h
          · exact profile_le_central hP h30 hlo' hhi (by linarith) (by linarith) (by linarith)
              (by linarith)
          · exact profile_le_reversedReflect 3 2 (τ := (1 + 5 * a) / 4) hP h30 hlo' hhi ha
              (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
        · exact profile_le_reversed 5 (δ := 0) hP h30 hlo' hhi ha
            (by linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith)
      · exact profile_le_reversedReflect 3 2 (τ := (1 + 5 * a) / 4) hP h30 hlo' hhi ha
          (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    · rcases le_total 0 (s - 9 / 4 * a - 1 / 4) with h | h
      · rcases le_total 0 (15 / 4 * a - 1 / 4) with h | h
        · rcases le_total 0 (-4 / 7 * s + a + 5 / 28) with h | h
          · exact profile_le_reversed 5 (δ := s - ((1 + 9 * a) / 4)) hP h30 hlo' hhi ha
              (by linarith) (by push_cast; linarith) (by push_cast; linarith)
              (by push_cast; linarith) (by push_cast; linarith)
          · rcases le_total 0 (-4 / 7 * s - 9 / 4 * a + 3 / 7) with h | h
            · exact profile_le_reversedReflect 5 2 (τ := (1 + 9 * a) / 4) hP h30 hlo' hhi ha
                (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
                (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            · rcases le_total 0 (-s + 11 / 4 * a + 1 / 4) with h | h
              · exact profile_le_reversed 6 (δ := 0) hP h30 hlo' hhi ha
                  (by linarith) (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
              · exact profile_le_reversed 6 (δ := s - ((1 + 11 * a) / 4)) hP h30 hlo' hhi ha
                  (by linarith) (by push_cast; linarith) (by push_cast; linarith)
                  (by push_cast; linarith) (by push_cast; linarith)
        · exact profile_le_reversedReflect 6 2 (τ := (1 + 11 * a) / 4) hP h30 hlo' hhi ha
            (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      · exact profile_le_reversed 5 (δ := 0) hP h30 hlo' hhi ha
          (by linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith)
  · exact profile_le_reversedReflect 2 2 (τ := 3 * a) hP h30 hlo' hhi ha
      (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end Erdos361.Row14
