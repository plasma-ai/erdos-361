module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.NearQuarter
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Row 18: the mixed caps above the quarter

On multiples of 210 with
`s ∈ [5/12, 4/9]` and a least positive member of scale `B = s/4 ≤ a ≤ 9s/28`, suppose
`P(s) > B`. Write `z₀, z₁` for the windows of length `a` through `s` and `s - a`, and
`p = P(s - 2a)`. Then `V = 2z₀ + p ≤ a` and `U = z₀ + 2z₁ ≤ a`.

The near-quarter bound applies up to `a = 11s/40`. Above that scale we use the following bounds.

- The mixed triple `(s, s, s - 2a)` gives `V ≤ a`, since `5s - 1 - 10a ≤ 0` there.
- The repeated slot `(s, s - a, s - a)` (with `j = 2`) gives `U ≤ a + (8s - 2 - 11a)₊/24`.
- If `U = a + Δ` with `Δ > 0`, the triple `(s, s - a, s - a)` saturates with index `e ≥ 8` and a
  repeated short support of rank `q ≤ (e + 1)/3` holding every label of the prefix through
  `s - 2a`. Purity gives `e p ≤ (s - 3a) + (q - 1)(g - eΔ)₊`, `g = 4s - 1 - 6a`. If
  `g > eΔ`, then `e p ≤ (s - 3a) + (e - 2) g/3`, and `U = 2P(s) - z₀ - 2p` with `V ≤ a` gives
  `eΔ > e(3a/2 - 3s/2 + 1/2) + g - 3(s - 3a)/2 ≥ g`, a contradiction. So `e p ≤ s - 3a`, and
  `P(s) = U/2 + V/4 + 3p/4 ≤ 3a/4 + 3(s - 3a)/32 + (8s - 2 - 11a)₊/48 < s/4`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **The mixed caps above the quarter**. On multiples of 210 with
`s ∈ [5/12, 4/9]`, a standing profile of scale `s/4 ≤ a ≤ 9s/28` with `P(s) > s/4` has
`2z₀ + p ≤ a` and `z₀ + 2z₁ ≤ a`, where `z₀ = P(s) - P(s - a)`, `z₁ = P(s - a) - P(s - 2a)` and
`p = P(s - 2a)`. -/
theorem mixedCaps_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (hR : s / 4 < P s) (has : s / 4 ≤ a) (has' : a ≤ 9 * s / 28) :
    2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a ∧
      (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a := by
  classical
  rcases le_total a (11 * s / 40) with hnq | hnq
  · exact absurd hR (not_lt.mpr (profile_le_nearQuarter hP h210 hlo hhi has hnq))
  have ha : 0 < a := by linarith
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  -- `V ≤ a` by the mixed triple `(s, s, s - 2a)`.
  have hV := mixedTriple_le_of_short (k := 2) hP h210 ha (t := s) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hV
  rw [max_eq_left (show 5 * s - 1 - 3 * (2 * a) - 4 * a ≤ 0 by linarith), zero_div,
    add_zero] at hV
  simp only [windowMass, h3, sub_zero] at hV
  refine ⟨by linarith, ?_⟩
  -- `U ≤ a + (8s - 2 - 11a)₊/24` by the repeated slot `(s, s - a, s - a)`.
  have hR2 := T3.repeatedSlotTriple (d := 210) (m := 8) (by norm_num) (by norm_num)
    (fun e he hd h4 => T3.eight_le_of_not_dvd_210 he hd h4) U S P a _ a (s - a) s 2 hP h210 hx
    (Or.inr rfl) (by linarith) (by linarith) (by linarith) (by push_cast; linarith)
    (fun _ => by linarith) (fun h => absurd h (by norm_num))
  rw [min_eq_left (show a ≤ s - a - a by linarith)] at hR2
  have hU2 : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤
      a + max 0 ((8 * s - 2 - 11 * a) / 3) / 8 := by
    refine le_of_eq_of_le ?_ (hR2.trans_eq ?_)
    · simp only [windowMass, show s - a - a = s - 2 * a by ring]
      push_cast
      ring
    · push_cast
      ring_nf
  -- Suppose `U > a`.
  by_contra! hU
  set Δ := (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) - a with hΔdef
  have hΔ0 : 0 < Δ := by linarith
  set tv : Fin 3 → ℝ := ![s, s - a, s - a] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * s - 2 * a := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, -, hnestA⟩, -, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ tv T hP h210 hx hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hΔdef, windowMass, show s - a - a = s - 2 * a by ring]
        ring) hΔ0
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have he : (0 : ℝ) < e := by linarith
  rw [htvsum] at hpure
  -- The repeated short support has rank `q` with `3q ≤ e + 1`.
  have hA12 : A 1 = A 2 := (hnestA 1 2 (by simp [htv])).antisymm (hnestA 2 1 (by simp [htv]))
  have hA10 : A 1 ⊆ A 0 := hnestA 1 0 (by simp [htv]; linarith)
  have hq3 : 3 * ((A 1).card : ℝ) ≤ e + 1 := by
    have := Finset.card_le_card hA10
    rw [Fin.sum_univ_three, ← hA12] at hAcard
    exact_mod_cast (by omega : 3 * (A 1).card ≤ e + 1)
  have hq1 : (1 : ℝ) ≤ (A 1).card := by exact_mod_cast Finset.card_pos.mpr ⟨0, hA0 1⟩
  -- Every label of the prefix through `s - 2a` is in the short support.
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
  rw [max_eq_right (show (0 : ℝ) ≤ s - 2 * a - a by linarith)] at hF
  -- The purity height is above `s - 2a`, so `e p ≤ s - 3a`.
  have heΔ := mul_pos he hΔ0
  have hEp : e * P (s - 2 * a) ≤ s - 2 * a - a := by
    rcases max_cases 0 (s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * Δ)) with
      ⟨hmx, -⟩ | ⟨hmx, hg⟩
    · rw [hmx, mul_zero, add_zero] at hF
      exact hF
    exfalso
    rw [hmx] at hF
    have h₁ := mul_lt_mul_of_pos_left
      (show 2 * (s / 4) - 3 * a / 2 - 3 * P (s - 2 * a) / 2 < Δ by linarith) he
    have h₂ := mul_le_mul_of_nonneg_left
      (show s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * Δ) ≤ 4 * s - 1 - 6 * a by linarith)
      (show (0 : ℝ) ≤ (A 1).card - 1 by linarith)
    have h₃ := mul_le_mul_of_nonneg_right (show ((A 1).card : ℝ) - 1 ≤ (e - 2) / 3 by linarith)
      (show (0 : ℝ) ≤ 4 * s - 1 - 6 * a by linarith)
    have h₄ := mul_le_mul_of_nonneg_right he8
      (show (0 : ℝ) ≤ 2 * (s / 4) - 3 * a / 2 - (4 * s - 1 - 6 * a) / 2 by linarith)
    linarith
  have hp : P (s - 2 * a) ≤ (s - 3 * a) / 8 := by
    have h₁ : P (s - 2 * a) ≤ (s - 3 * a) / e := by
      rw [le_div_iff₀ he]
      linarith
    exact h₁.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) he8)
  rcases max_cases 0 ((8 * s - 2 - 11 * a) / 3) with ⟨hmx, -⟩ | ⟨hmx, -⟩ <;>
    rw [hmx] at hU2 <;> linarith

end Erdos361.Row18
