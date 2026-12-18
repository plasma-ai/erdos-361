module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.Fifth
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Row 18 just above the quarter

On
multiples of 210 with `s ∈ [5/12, 4/9]` and a least positive member of scale
`B = s/4 ≤ a ≤ 11B/10`, suppose `P(s) > B`. Write `z₀, z₁` for the windows of length `a` through
`s` and `s - a`, and `p = P(s - 2a)`, the whole prefix below them since `s - 3a ≤ a`. Put
`Q = z₁ + p`, `V = 2z₀ + p` and `U = z₀ + 2z₁`.

- The half pair gives `Q ≤ a/2` and the mixed triple `(s, s, s - 2a)` gives
  `V ≤ a + (5s - 1 - 10a)₊/16 ≤ a + (11B - 10a)/16` (`mixedTriple_le_of_short`).
- The identity `U = 5P(s) - 2V - 3Q` then gives `U > a + ω`, `ω = 29B/8 - 13a/4 > 0`. So the
  triple `(s, s - a, s - a)` saturates with index `e ≥ 8`, and its purity height
  `1 - 3s + 4a + eΔ` exceeds `s - 2a` because `8ω ≥ 4s - 6a - 1`. The prefix through `s - 2a`
  therefore has label zero, so `e p ≤ s - 3a`, and the rank sum gives `U ≤ a + a/e`.
- Then `P(s) = U/2 + V/4 + 3p/4 ≤ 3a/8 + 35B/64`, which is below `B` for `a < 29B/24`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **Row 18 just above the quarter.** On multiples of 210 with `s ∈ [5/12, 4/9]`, a standing
profile of scale `s/4 ≤ a ≤ 11s/40` has `P(s) ≤ s/4`. -/
theorem profile_le_nearQuarter {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (has : s / 4 ≤ a) (has' : a ≤ 11 * s / 40) : P s ≤ s / 4 := by
  classical
  by_contra! hR
  have ha : 0 < a := by linarith
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  -- The half pair and the mixed triple `(s, s, s - 2a)`.
  have hQ := pair_le hP h210 (by linarith) hhi hR ha (u := s - a) (v := s - 2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hV := mixedTriple_le_of_short (k := 2) hP h210 ha (t := s) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hV
  have hVb : max 0 (5 * s - 1 - 3 * (2 * a) - 4 * a) ≤ 11 * s / 4 - 10 * a :=
    max_le (by linarith) (by linarith)
  simp only [windowMass, show s - a - a = s - 2 * a by ring, h3] at hQ hV
  -- The excess `Δ > ω` of the triple `(s, s - a, s - a)`.
  set Δ := (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a with hΔdef
  have hΔ : 29 * s / 32 - 13 * a / 4 < Δ := by linarith
  have hΔ0 : 0 < Δ := by linarith
  set tv : Fin 3 → ℝ := ![s, s - a, s - a] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * s - 2 * a := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, -, -⟩, ⟨-, hZA⟩, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ tv T hP h210 hx hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hΔdef, windowMass, show s - a - a = s - 2 * a by ring]
        ring) hΔ0
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have he : (0 : ℝ) < e := by linarith
  have heΔ := mul_le_mul_of_nonneg_right he8 hΔ0.le
  rw [htvsum] at hpure
  -- The rank sum: `U ≤ a + a/e`.
  have hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a + a / 8 := by
    have h₀ := hZA 0
    have h₁ := hZA 1
    have h₂ := hZA 2
    simp [htv, windowMass, show s - a - a = s - 2 * a by ring] at h₀ h₁ h₂
    rw [Fin.sum_univ_three] at hAcard
    have hcard : ((A 0).card + (A 1).card + (A 2).card : ℝ) = e + 1 := by exact_mod_cast hAcard
    have hsum : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ (e + 1) * a / e := by
      rw [← hcard, add_mul, add_mul, add_div, add_div]
      linarith
    have hae : (e + 1 : ℝ) * a / e = a + a / e := by field_simp
    have h8 : a / e ≤ a / 8 := div_le_div_of_nonneg_left ha.le (by norm_num) he8
    linarith
  -- The prefix through `s - 2a` has label zero: `e p ≤ s - 3a`.
  have hT1 := hTlim 1
  simp [htv] at hT1
  have hs2 : 0 ≤ s - 2 * a := by linarith
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊(s - 2 * a) * n⌋₊ → (z : ZMod e) ∈ A 1 := by
    filter_upwards [hev, hT1.eventually (lt_mem_nhds (show s - 2 * a < s - a by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hTn hn0
    obtain ⟨hey, -, hrow, -⟩ := hn
    intro z hz hzτ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzT : z ≤ T 1 n := by
      have h₁ : (z : ℝ) ≤ (s - 2 * a) * n :=
        (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hs2 hn'.le))
      have h₂ : (s - 2 * a) * n < T 1 n := by rwa [lt_div_iff₀ hn'] at hTn
      exact_mod_cast (h₁.trans h₂.le)
    rw [← hrow 1, ← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hF := mul_profile_le_of_pure hP hs2 (by linarith) (hA0 1) hθ hlab hpure
  rw [max_eq_left (show s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * Δ) ≤ 0 by linarith),
    mul_zero, add_zero, max_eq_right (show (0 : ℝ) ≤ s - 2 * a - a by linarith)] at hF
  have hp : P (s - 2 * a) ≤ (s - 3 * a) / 8 := by
    have h₁ : P (s - 2 * a) ≤ (s - 3 * a) / e := by
      rw [le_div_iff₀ he]
      linarith
    exact h₁.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) he8)
  linarith

end Erdos361.Row18
