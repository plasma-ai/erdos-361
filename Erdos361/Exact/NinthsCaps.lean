module

public import Erdos361.Exact.NinthsData
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Mixed triples at four ninths

The repeated-slot estimate applies on both sides of the transition at `11/90`.
Below that scale the half pair forces enough excess to put the whole short
prefix in the zero class. Above it the mixed triple has no error term. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

theorem ninths_caps {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (D : NinthsData U S P a) (hc : NinthsCap U S P) (ha : 1 / 9 ≤ a) (hu : a < 2 / 15) :
    11 / 90 < a ∧ 4 / 27 - a ≤ P (4 / 9 - 2 * a) ∧
      1 / 9 + P (4 / 9 - a) - 2 * P (4 / 9 - 2 * a) ≤ a ∧
      2 * (1 / 9 - P (4 / 9 - a)) + P (4 / 9 - 2 * a) ≤ a := by
  classical
  have hP := D.hP
  have h210 := D.hS.mono fun _ h => h.1
  have hm := D.hm
  generalize hs : (4 : ℝ) / 9 = s at hm ⊢
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha0
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  have hQ := hc hx (s - a) (s - 2 * a) (by linarith) (by linarith) (by linarith) (by linarith)
  have hV := mixedTriple_le_of_short (k := 2) hP h210 ha0 (t := s) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hV
  simp only [windowMass, show s - a - a = s - 2 * a by ring, h3, sub_zero] at hQ hV
  suffices hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a by
    have hmin : 11 / 90 < a := by
      by_contra! hmin
      rw [max_eq_right (by linarith)] at hV
      linarith
    rw [max_eq_left (by linarith)] at hV
    exact ⟨hmin, by linarith, by linarith, by linarith⟩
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
    rcases le_or_gt a (11 / 90) with hn | hn
    · rw [max_eq_right (by linarith)] at hV
      have hΔ : 29 * s / 32 - 13 * a / 4 ≤ Δ := by linarith
      have h8 := mul_le_mul_of_nonneg_right he8 hΔ0.le
      rw [max_eq_left (by linarith), mul_zero, add_zero] at hF
      exact hF
    rw [max_eq_left (by linarith)] at hV
    rcases max_cases 0 (s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * Δ)) with
      ⟨hmx, -⟩ | ⟨hmx, hg⟩
    · rw [hmx, mul_zero, add_zero] at hF
      exact hF
    exfalso
    rw [hmx] at hF
    have h₁ := mul_le_mul_of_nonneg_left
      (show 2 * (s / 4) - 3 * a / 2 - 3 * P (s - 2 * a) / 2 ≤ Δ by linarith) he.le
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
  rw [max_eq_right (by linarith)] at hU2
  rcases max_cases 0 (5 * s - 1 - 3 * (2 * a) - 4 * a) with ⟨hmx, -⟩ | ⟨hmx, -⟩ <;>
    rw [hmx] at hV <;> linarith

end Erdos361.Reciprocal
