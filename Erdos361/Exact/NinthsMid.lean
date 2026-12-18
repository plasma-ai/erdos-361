module

public import Erdos361.Exact.NinthsData
import Erdos361.Exact.NinthsCaps
import Erdos361.Exact.NinthsLev
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Middle minima at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Any excess forces the whole prefix through the period into the
zero class. Its density is then at most one eighth of its width. -/
private theorem ninths_mid_triple (D : NinthsData U S P a) {y : ℕ → ℕ} {b t : ℝ}
    (hy : IsActualPeriod U S y b) (hab : a ≤ b) (hb : b ≤ 4 / 9)
    (hp : b - a < 8 * P b) (ht : 0 ≤ t) (htb : t ≤ 1 / 9 + b) :
    2 * windowMass P b (4 / 9) + windowMass P b t ≤ b := by
  by_contra! hgt
  set Δ := 2 * windowMass P b (4 / 9) + windowMass P b t - b
  have hΔ : 0 < Δ := sub_pos.mpr hgt
  have hb0 := hy.pos
  let tv : Fin 3 → ℝ := ![4 / 9, 4 / 9, t]
  have htv (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + b := by
    fin_cases i <;> simp [tv] <;> constructor <;> linarith
  have hsum : ∑ i, tv i ≤ 1 + b := by simp [tv, Fin.sum_univ_three]; linarith
  have hw : ∑ i, windowMass P b (tv i) = b + Δ := by
    simp [tv, Fin.sum_univ_three, Δ]
    ring
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) D.hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hT, hbudget, hnest, -⟩ := inwardTrim U S P y b (fun n => n) 1 3 tv
    D.hP.toIsProfile hy hone (by linarith) (fun i => (htv i).1) hsum
  obtain ⟨e, -, -, θ, he, -, hθ, -, ⟨-, hed, he4⟩, -, -, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a y b Δ tv T D.hP (D.hS.mono fun _ h => h.1) hy hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) hw hΔ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he hed (he4 (by norm_num) htv)
  let : NeZero e := ⟨he.ne'⟩
  have h := Row18.mul_profile_le_of_pure D.hP hb0.le (by linarith)
    (Finset.mem_univ (0 : ZMod e)) hθ (Eventually.of_forall fun _ _ _ _ => Finset.mem_univ _) hpure
  have hH : b ≤ 1 - ∑ i, tv i + 2 * b + e * Δ := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e) hΔ.le]
  rw [max_eq_right (sub_nonneg.mpr hab), max_eq_left (sub_nonpos.mpr hH), mul_zero] at h
  linarith [mul_le_mul_of_nonneg_right he8 (profile_nonneg D.hP.toIsProfile b)]

/-- The top of the short prefix need not reach its cutoff. Trim the
third slot at `1/9 + b` when the triple would exceed the budget. -/
private theorem ninths_mid_period (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 8 / 63 < a) (hu : a < 2 / 15) {y : ℕ → ℕ} {b : ℝ}
    (hy : IsActualPeriod U S y b) (hl : 8 / 27 - a ≤ b) (hr : b ≤ 4 / 9 - 2 * a)
    (hp : 4 / 27 - a ≤ P b) : False := by
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hpair := hc (leastPositive_actualPeriod D.hP (by linarith)) (2 * a) (2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [windowMass, hz (2 * a - a) (by linarith), sub_zero] at hpair
  set t := min (4 / 9 - b) (1 / 9 + b) with ht
  have ht₁ : t ≤ 4 / 9 - b := min_le_left _ _
  have ht₂ : t ≤ 1 / 9 + b := min_le_right _ _
  have hcap := ninths_mid_triple (t := t) D hy (by linarith) (by linarith) (by linarith)
    (le_min (by linarith) (by linarith)) ht₂
  simp only [windowMass, D.hm, hz (t - b) (by linarith), sub_zero] at hcap
  have h₁ := profile_sub_le D.hP.toIsProfile (by linarith : 2 * a ≤ 4 / 9 - b)
  have h₂ := profile_sub_le D.hP.toIsProfile ht₁
  rw [min_def] at ht
  split at ht <;> linarith

/-- The mixed triples force enough mass in the short prefix for the
sixth and seventh Lev intervals to give an impossible period. -/
theorem ninths_mid (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 1 / 9 ≤ a) (hu : a < 2 / 15) : False := by
  obtain ⟨ha', hp, -, -⟩ := ninths_caps D hc ha hu
  obtain ⟨ha'', y, b, hy, hl, hr, hPb⟩ := ninths_lev D ha' hu hp
  exact ninths_mid_period D hc ha'' hu hy hl hr (hPb.symm ▸ hp)

end Erdos361.Reciprocal
